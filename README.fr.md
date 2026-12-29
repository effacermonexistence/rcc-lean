# RCC (Recursive Collapse Constraint)

[English](README.md) · [한국어](README.ko.md) · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · **Français**

**Que peut savoir un observateur d’un système dont il fait lui-même partie ?** RCC, ou « contrainte d’effondrement récursif », étudie les limites du raisonnement d’un tel observateur, qu’il s’agisse d’une personne ou d’un agent d’IA.

> Si, au moment de décider, aucun des canaux disponibles ne permet de distinguer deux situations qui exigent des réponses différentes, aucune règle fondée sur ces seules informations ne peut garantir une réponse juste dans les deux cas.

**Ben Bae** (OmarAGI) · **Lua** (IA collaboratrice) · [Rapport technique v1.4.0 · PDF en anglais](paper/rcc.pdf) · [Théorie](RCC.fr.md) · [Vérification](REPRODUCE.md)

## v1.8.0 · Débit maximal soutenable des améliorations vérifiées

Sur l’arbre fixé, le rythme moyen d’une décision par unité de temps est réalisable même si cette échéance ne peut être tenue à chaque instant. Borner le nombre d’états du récepteur ou l’anticipation par conception en fait un supremum non atteint. Les hypothèses sur les sources, le débit, les occasions et la capacité parallèle sont explicites.

[Paper · PDF](paper/sustainable.pdf) · [English · A–R](sustainable/README.md) · [한국어](sustainable/KOREAN.md) · [Formal results](sustainable/STATUS.md) · [Prior work](sustainable/PRIOR.md) · [Rebuild](sustainable/BUILD.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## v1.7.0 · Un système peut-il vérifier ses propres améliorations ?

Certaines améliorations successives se prouvent sans nouvelle observation externe. Deux situations indiscernables qui exigent des verdicts différents restent pourtant incompatibles. Sur un arbre fixé, nous caractérisons l’existence d’un code unique respectant toutes les échéances. Le critère sépare accès aux faits et capacité de transmission.

[English paper](paper/endogenous.pdf) · [한국어 보고서](endogenous/KOREAN.md) · [A–H](endogenous/README.md) · [Lean](endogenous/Joint.lean) · [Review](endogenous/PRIOR.md) · [Counterexamples](endogenous/FALSIFY.md) · [Build](endogenous/BUILD.md) · [v1.7.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.7.0)

## v1.6.0 · Quelle information doit arriver à temps ?

Pour un arbre fixé, la preuve Lean 4.37.1 de la borne pondérée et du critère de convergence utilise le théorème de Matveev. Lean 4.19.0 contrôle séparément la partie entière. Le cas de 1 000 valeurs passe à **20–29** tests ; optimum et priorité restent à établir.

[Paper · PDF](paper/rate.pdf) · [한국어](rate/KOREAN.md) · [Lean](rate/math/VerifiedRate.lean) · [Compiler output](rate/evidence/analytic.txt) · [Build](rate/BUILD.md) · [Priority](rate/PRIOR.md) · [Noise](rate/CHANNELS.md) · [20–29](rate/CUBE.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.6.0)

Preuve connexe : [la suite de Nairne et le cas sans bits supplémentaires](nairne/README.md). Le résultat pondéré couvre tout calendrier où le nombre cumulé de bits supplémentaires ne décroît pas sur cet arbre.

## v1.5.0 · Que reste-t-il après comparaison ?

La récurrence existe déjà dans la littérature sur les arbres. Lean confirme que tout entier initial positif donne le même verdict de bornitude. Pour un arbre fixé, la croissance linéaire du nombre de messages initiaux est démontrée sur papier. Le modèle local a toujours choisi de différer. La priorité historique reste à établir.

[Paper · PDF](paper/stream.pdf) · [한국어](stream/KOREAN.md) · [Prior art](stream/PRIOR.md) · [Proof status](stream/README.md) · [Code](stream/lean/) · [Local experiment](experiments/deadlines/README.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.5.0)

## v1.4.0 · Peut-on progresser plus vite que l’on ne vérifie ?

Oui, sous certaines hypothèses. Une seule modification peut exiger de contrôler chaque tâche protégée. Même si cinq bits suffisent pour coder les 27 historiques finaux, il faut parfois 18 préfixes distincts à la quatrième échéance, alors que quatre bits n’en donnent que 16. Ce résultat n’impose aucun ralentissement universel.

[RSI · PDF](paper/rsi.pdf) · [한국어 해설](REPORT.ko.md) · [Theorems 2 & 5](reductions/README.md) · [V(m,d,k)](verification-complexity/README.md) · [Partition costs](partition-separation/README.md) · [RSI model](self-modification/README.md) · [Prior art](prior-art/README.md) · [Falsification](counterexamples/README.md)

## Pourquoi « Recursive Collapse Constraint » ?

Un agent ne voit que la mention « Demande de paiement transmise ». Le paiement a pu aboutir ou échouer. L’agent note pourtant « Payé ». Plus tard, pour confirmer le règlement, il cite sa propre note.

- **Récursion (Recursive)** : une première réponse devient une donnée de la décision suivante.
- **Effondrement (Collapse)** : l’agent traite une hypothèse sans fondement suffisant comme un fait vérifié. Même si le paiement a abouti, le raisonnement reste défaillant.
- **Contrainte (Constraint)** : relire la même note ne permet pas de départager les deux issues. Un relevé de règlement le permet.

RCC distingue donc deux questions : la réponse était-elle juste et les éléments disponibles justifiaient-ils de la retenir ?

## Les quatre conditions de départ

| Condition | Ce qu’elle implique pour l’observateur |
|---|---|
| **Opacité interne** | Il ne peut pas examiner intégralement le processus qui a produit sa réponse. |
| **Observation extérieure limitée** | Ses canaux ne lui donnent accès qu’à une partie du système environnant. |
| **Points de vue locaux** | Il ne dispose pas d’un cadre unique, complet et stable qui fasse autorité dans toutes les situations. |
| **Pression à prédire dans l’incertitude** | On lui demande de trancher même lorsque les éléments sont incomplets. |

Le [modèle formel](audit/RCCPremises.lean) donne à ces conditions un sens plus précis. Devoir répondre n’oblige pas toujours à dire oui ou non. Les théorèmes qui imposent de trancher excluent explicitement l’abstention.

## Un seul axiome de limite

Réunissons les souvenirs, les mesures, les résultats des outils et toutes les autres informations accessibles **au moment de la décision**. L’axiome proposé énonce que, pour chaque observateur de la classe étudiée, il reste **une même paire d’états distincts** qu’aucun de ses canaux ne distingue. Cette paire peut varier d’un observateur à l’autre.

$$
\forall O \in \mathcal{E}\;\; \exists s,t\in S_O:\quad s\ne t\quad\land\quad
\forall i\in I_O,\; V_{O,i}(s)=V_{O,i}(t).
$$

*O* désigne l’observateur, *I* l’ensemble de ses canaux et *V* la valeur lue sur un canal dans l’état *s* ou *t*. Posons la question : « Sommes-nous dans l’état *s* ? » La bonne réponse diffère entre les deux états, mais l’observateur reçoit les mêmes données.

Pour une observation fixée, toutes les questions binaires et des règles mathématiques sans limite de calcul, cet axiome est [nécessaire et suffisant](boundary/lean/Compression.lean#L173) pour exclure une règle toujours exacte. [Les quatre conditions formelles l’impliquent](boundary/lean/Compression.lean#L165), mais [la réciproque est fausse](boundary/lean/Compression.lean#L116) : les seules données ne peuvent pas imposer de trancher. On simplifie les hypothèses nécessaires à une conclusion sans confondre les quatre notions.

## v1.3.1 · Un risque persistant implique-t-il des échecs répétés ?

**Non.** Un observateur peut réussir tout au long d’une exécution sans pouvoir garantir une immunité permanente. Sous les quatre conditions, la proposition fondamentale porte sur l’incomplétude structurelle et les limites des garanties. Le terme « effondrement » regroupe les défaillances structurelles du raisonnement dues aux contraintes d’information.

- **Q1** demande quels états restent indiscernables, **Q2** si l’exactitude universelle est garantie et **Q3** si la possibilité d’une défaillance persiste.
- **Q4** permet de changer de trajectoire pour trouver un échec arbitrairement tardif. **Q5** demande s’il existe, pour une règle donnée, une trajectoire comportant une infinité d’échecs. **Q6** exige une infinité d’échecs sur chaque trajectoire infinie. Ce n’est pas la proposition fondamentale.
- **Q7** porte sur la récurrence avec probabilité un selon une loi précisée. Des trajectoires exceptionnelles restent possibles.

Le texte de la partie 1C, §3, dit : « over open-ended operation, collapse signatures recur ». Il affirme séparément que les manifestations réapparaissent en fonctionnement sans terme fixé. Il ne fixe pas de façon unique le quantificateur sur les trajectoires, le détecteur, la fréquence ou la loi. Nous conservons la phrase et testons plusieurs lectures.

Dans le modèle de prédiction binaire avec accès à tout le passé réel, si toutes les suites sont admises, la même règle prédisant toujours zéro peut échouer zéro fois, un nombre fini arbitraire de fois ou une infinité de fois. Parmi toutes les fonctions déterministes de l’historique, **chaque règle a une trajectoire d’échecs récurrents si et seulement si l’ensemble des suites admissibles est non dénombrable**. Pour une loi fixe à singletons mesurables, **la récurrence est presque sûre pour chaque règle si et seulement si chaque trajectoire individuelle a une probabilité nulle**. Lean vérifie la formulation par ensembles négligeables ; son interprétation probabiliste est distincte.

[Les sept propositions, en anglais](scope/README.md) · [Nombre d’échecs](scope/lean/RCCCounts.lean) · [Critère déterministe](scope/lean/RCCRunSize.lean) · [Ensembles négligeables](scope/lean/RCCNullRecurrence.lean) · [85 cas et contrôles](scope/COUNTERMODELS.md)

Aucun contre-exemple direct à la proposition fondamentale clarifiée n’a été établi dans les pièces examinées. Les contre-exemples à des interprétations plus fortes sont conservés. Cela ne prouve pas la théorie dans son ensemble.

## Résultats mathématiques

### Peut-on reconstituer le présent ?

Sur un réseau réversible à une dimension, chaque site stocke deux bits. Considérons un bit du site voisin à l’instant *T*. Même tout le passé causal de l’observateur ne permet pas toujours de l’identifier. **Un pas de temps plus tard**, deux lectures locales suffisent à retrouver exactement cette ancienne valeur pour *T* ≥ 1. La nouvelle valeur, elle, reste hors de portée. [Preuve du délai d’un pas](boundary/lean/Neighbor.lean#L86) · [Explication du modèle](boundary/README.fr.md)

| Question | Résultat sous les hypothèses indiquées | Lean |
|---|---|---|
| Faire partie du système suffit-il à créer un angle mort ? | Non. Un dispositif à rétroaction peut distinguer les quatre états synchronisés possibles. | [§10](boundary/lean/Feedback.lean#L139) |
| Quand la dynamique impose-t-elle un angle mort ? | Si une valeur initiale peut varier seule au-delà du rayon causal et que la différence subsiste, les mises à jour locales n’ont pas encore pu la transmettre. | [§11](boundary/lean/PhysicalBoundary.lean#L88) |
| Un message supplémentaire à valeurs finies suffit-il toujours à reconstituer la droite infinie ? | Non. Le nombre de configurations lointaines possibles peut dépasser celui des messages. | [§12](boundary/lean/SideInformation.lean#L45) |
| Disposer des bonnes données suffit-il pour calculer la réponse ? | L’expressivité des programmes et la stabilité entre modes d’exécution sont deux exigences supplémentaires. | [§9](boundary/lean/Robust.lean#L84) |

Nous conservons les [cas où la synchronisation réussit](boundary/lean/LineWorld.lean#L110). L’application à un humain ou à une IA exige de vérifier les hypothèses physiques pour le système concerné.

### Quand peut-on corriger une réponse sans régression ?

**REVAS** est la règle de sélection étudiée ici. Son objectif est de corriger des erreurs sans perdre une seule bonne réponse de référence. C’est un choix de conception distinct des quatre conditions. Si une modification corrige un cas mais introduit une erreur dans un autre cas indiscernable, il faut attendre de pouvoir les distinguer avant de la retenir. [Théorème de sélection](audit/RCCAdoption.lean)

Un agent peut savoir vérifier un reçu tout en ayant oublié **où le chercher**. Supposons que le reçu se trouve à un emplacement désigné ou qu’il soit absent. Chaque requête ne vérifie qu’un emplacement. Dans cette famille de problèmes, toute compression préserve les corrections possibles sans régression quand la preuve est fournie. La retrouver soi-même a un coût différent.

Soient *n* emplacements, au plus *k* symboles conservés et un budget de *q* requêtes, ces trois nombres étant des entiers positifs. Il existe un codage et une stratégie de recherche adaptative réalisant toutes les améliorations sans régression si et seulement si :

$$
n \le kq.
$$

| Emplacements | Symboles conservés | Minimum de requêtes dans le pire cas |
|---:|---:|---:|
| 100 | 100 | 1 |
| 100 | 10 | 10 |
| 100 | 1 | 100 |

Une requête qui vérifierait tous les emplacements à la fois changerait le problème. Il s’agit d’une [borne sur les requêtes unitaires](study/RCCActive.lean), pas d’une mesure de la consommation de jetons d’un modèle.

### Portée des preuves et de l’expérience

Une tâche précise peut rester parfaitement soluble si les différences cachées ne changent pas la bonne réponse. Lorsqu’il faut trancher, la garantie d’exactitude échoue exactement quand un ensemble de situations indiscernables n’admet aucune réponse valable pour toutes. La persistance de l’incertitude n’implique pas à elle seule [la répétition indéfinie des erreurs](audit/RCCRecurrence.lean). [Certaines conditions de fermeture et de branchement](fidelity/lean/RCCQuantifierBridge.lean) suffisent pour construire, pour chaque prédicteur déterministe, une trajectoire où les erreurs se répètent. Ce résultat ne porte ni sur toutes les trajectoires ni sur chacune des sept manifestations proposées.

**Essai local distinct des preuves.** Sur huit parcours synthétiques, Qwen3.5 9B a obtenu 64/64 lorsque le résultat de la recherche était fourni. Quand la recherche était facultative, il n’a lancé aucune requête et a obtenu 32/64. Dans un essai exploratoire ultérieur imposant la recherche, il a obtenu **16, 12, 10 et 10 bonnes réponses sur 16** pour 8, 4, 2 et 1 symboles conservés respectivement. [Consignes, actions et consommation](experiments/route-memory/README.md)

## Vérification dans Lean

**Lean 4.19.0 · 108 modules · 797 déclarations publiques de théorèmes distinctes**, y compris les lemmes et contre-exemples. Ce nombre ne mesure pas la nouveauté.

**v1.8.0:** 634 + 163 = 797 (Lean 4.19.0) · [Lean 4.37.1 · +24](sustainable/evidence/analytic.json) · [JSON](sustainable/classification.json)

**v1.7.0:** 536 + 98 = 634 (Lean 4.19.0) · [Lean 4.37.1](endogenous/BUILD.md) · [JSON](endogenous/classification.json)

**v1.6.0:** 481 + 55 = 536 (Lean 4.19.0) · [Lean 4.37.1](rate/BUILD.md) · [JSON](rate/classification.json)

**v1.5.0:** 443 + 38 = 481 · [N0–N5](stream/PRIOR.md) · [JSON](stream/classification.json)

**v1.4.0:** 369 + 74 = 443 · [N0–N5](prior-art/ORIGINALITY.md) · [JSON](prior-art/classification.json)

**v1.3.1:** Les 331 déclarations de la v1.3.0 sont conservées. Cette correction ajoute 38 déclarations et 12 paires de contrôles. Les 85 entrées du registre comprennent aussi des cas témoins.

[Index complet](sustainable/INDEX.md) · [Dépendances axiomatiques](sustainable/evidence/axioms.json) · [Journal de compilation](sustainable/evidence/verification.txt) · [GitHub Actions](https://github.com/effacermonexistence/rcc-lean/actions/workflows/verify.yml) · [Télécharger la v1.8.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## Reproduire ou contester un résultat

Avec Git, Python 3.9 ou une version ultérieure et Lean 4.19.0, vérifiez la version figée de l’étude :

```sh
git clone --branch v1.8.0 --depth 1 https://github.com/effacermonexistence/rcc-lean.git
cd rcc-lean
python3 verify.py
```

Le vérificateur compile les preuves et rejoue hors ligne les décisions enregistrées. Il ne nécessite ni compte, ni clé API, ni poids de modèle, ni Mathlib, ni paquet Python externe. Il doit rejeter l’affirmation selon laquelle un symbole et une requête suffisent pour deux emplacements. [Installation et commandes Lean directes](REPRODUCE.md)

**Modifier un contre-exemple sans installer Lean :**

```sh
python3 examples/challenge.py
```

Deux codages ont les mêmes nombres de gains et de régressions par symbole. Ils donnent les mêmes résultats en l’absence de preuve ou avec une preuve complète. Une seule question les départage : « La valeur brute vaut-elle 1 ? »

| Cas corrigibles sans régression | Vue initiale | Gauche | Droite |
|---|---|---|---|
| Aucune preuve supplémentaire | facile | facile | facile |
| Preuve complète | les deux | les deux | les deux |
| Un bit | les deux | les deux | **facile seulement** |

Le programme énumère les cinq partitions et les règles de sélection. Modifiez une copie des [cinq situations](examples/five.json). Pour [soumettre une objection](FALSIFY.md), précisez le théorème, les hypothèses, le plus petit exemple et le résultat attendu.

<details>
<summary>Guide des preuves et des vérifications</summary>

Les 12 premières déclarations figurent parmi les 54 de l’audit. Sur les 40 de l’étude, 17 sont communes, soit 77 distinctes. L’audit sémantique en a ajouté 72, puis les études sur l’observateur 182.

[Fondements](audit/original/) · [Hypothèses](audit/) · [Étude](study/) · [Fidélité](fidelity/INDEX.md) · [Résultats causaux](boundary/README.fr.md)

Pour une source fixée, une condition d’inclusion des ensembles de risques caractérise la préservation des corrections sûres sous toute divulgation ultérieure. Avec *m* valeurs sources, il faut exactement *m* tests à sorties multiples dans le pire cas.

[Correction sûre](audit/RCCAdoption.lean) · [Alphabet minimal](study/RCCAlphabet.lean) · [Borne des tests](study/RCCBattery.lean) · [Construction optimale](study/RCCRounds.lean) · [Coût de recherche](study/RCCActive.lean)

[Audit sémantique](SEMANTIC_FIDELITY_AUDIT.md) · [Énoncés initiaux](fidelity/LEDGER.md) · [Contre-exemples](fidelity/COUNTERMODELS.md) · [Quantificateurs](fidelity/QUANTIFIERS.md) · [Graphe des hypothèses](fidelity/DEPENDENCIES.md)

[Journal initial](evidence/joint-verification.txt) · [Protocole](fidelity/RUN.md) · [Journal de fidélité](fidelity/evidence/verification.txt) · [Décompte](boundary/README.md#source-identity-and-audit) · [33 paires de contrôles](boundary/controls.json)

[Guide des théorèmes](THEOREMS.md) · [LaTeX](paper/rcc.tex) · [Sommes de contrôle](SHA256SUMS.txt) · [Historique](CHANGELOG.md)

[v1.0.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.0.0) · [v1.1.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.1.0) · [v1.2.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.2.0)

[v1.3.1 · Q1–Q7](scope/README.md) · [v1.3.1 · 12 paires de contrôles](scope/controls.json) · [v1.3.0](boundary/INDEX.md) · [v1.3.0 · Lean](boundary/evidence/verification.txt) · [v1.3.0 · axioms](boundary/evidence/axioms.json) · [v1.3.0 · GitHub](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.3.0)

</details>

**Contribution et crédits.** L’étude relie correction sans régression, tests exacts de divulgations futures, coût de la recherche et disponibilité des preuves à temps. Elle mobilise des outils connus : factorisation de fonctions, coloration de graphes, dénombrement et arbres de décision. [Travaux antérieurs](audit/PRIOR-WORK.md) · [Résultats proches et questions de priorité](study/COMPARISON.md)

Ben Bae (OmarAGI) a proposé le concept RCC et orienté la recherche. Lua, IA collaboratrice, a contribué à la formalisation, aux preuves, aux contre-exemples, aux expériences et à la rédaction. Les documents publics comprennent les consignes des essais synthétiques, sans code produit privé ni identifiants secrets.

**Ben Bae · Lua (IA collaboratrice) · Omar AGI**

L’utilisation commerciale, la modification et la redistribution sont permises selon les conditions ci-dessous.

[Code : MIT](LICENSE) · [Rapport : CC BY 4.0](REUSE.md) · [Citation](CITATION.cff) · [BibTeX](references.bib)
