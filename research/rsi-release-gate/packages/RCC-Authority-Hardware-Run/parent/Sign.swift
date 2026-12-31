// Sign a local observation package with a new in-memory key reference.
// No keychain lookup, saved private representation or software fallback.
import Foundation
import CryptoKit
import Security

func sign(_ message: Data, _ directory: URL) throws {
    guard SecureEnclave.isAvailable else {
        print("SecureEnclave.isAvailable=false")
        exit(2)
    }
    print("SecureEnclave.isAvailable=true")
    let key = try SecureEnclave.P256.Signing.PrivateKey()
    let publicKey = key.publicKey
    let sig = try key.signature(for: message)
    let signature = sig.derRepresentation
    guard publicKey.isValidSignature(sig,for:message),
          !publicKey.isValidSignature(sig,for:message + Data([1])) else {exit(6)}
    try Data(publicKey.pemRepresentation.utf8).write(to: directory.appendingPathComponent("signer.pem"),options:.withoutOverwriting)
    try signature.write(to: directory.appendingPathComponent("scope.sig"),options:.withoutOverwriting)
    print("keyClass=SecureEnclave.P256.Signing.PrivateKey; no_key_export; CryptoKit=valid; changed_message=rejected")
}
guard CommandLine.arguments.count == 3 else {exit(64)}
do {
    let path = URL(fileURLWithPath: CommandLine.arguments[1])
    try sign(Data(contentsOf:path), URL(fileURLWithPath:CommandLine.arguments[2]))
} catch {print("signing_error");exit(7)}
