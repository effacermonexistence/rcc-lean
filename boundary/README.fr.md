# Quand un observateur intégré au système peut-il connaître le présent ?

[English](README.md) · [한국어](README.ko.md) · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · **Français**

[Accueil](../README.fr.md) · [Théorie RCC](../RCC.fr.md) · [Q1–Q7 · v1.3.1](../scope/README.md) · [Article en anglais](../paper/rcc.pdf)

**Ben Bae (OmarAGI) · Lua (IA collaboratrice) · Omar AGI**

L’observateur fait partie du système qu’il décrit. Si on réunit toutes les données disponibles au moment de décider, un même décodeur peut-il reconstituer **l’ensemble du système à cet instant** dans chaque situation admissible ?

## Un pas de temps de différence

Sur la droite des entiers, chaque site contient deux bits. À chaque pas, le premier reçoit le OU exclusif des deux anciens bits du voisin de droite. Le second reçoit le premier ancien bit du voisin de gauche. Toutes les configurations initiales sont admises. L’observateur occupe le site 0. La question porte sur le premier bit du site 1.

| Données disponibles jusqu’à | Instant visé | Identification garantie ? |
|---|---|---|
| T | T | Non, même avec le cône causal passé complet. |
| T+1 | T | Oui pour T ≥ 1, à partir de deux lectures locales. |
| T+1 | T+1 | Non, la limite s’applique de nouveau au présent. |

Inversons uniquement le premier bit initial du site T+1. À T, la différence n’a pas atteint le site 0 mais elle a modifié le bit visé au site 1. Le OU exclusif des premiers bits du site 0 aux instants T+1 et T−1 permet de retrouver sa valeur passée. La paire de configurations peut changer avec l’échéance. On ne déduit pas des échecs répétés sur une trajectoire unique. [Preuve](lean/Neighbor.lean#L86) · [Anneaux finis](checks/sync.py)

## Quatre étapes du raisonnement

1. **Observation conjointe.** Pour une observation fixe et des décodeurs mathématiques sans restriction, répondre exactement à toutes les questions binaires équivaut à distinguer tous les états. Les seules observations n’imposent pas l’obligation de trancher. [Réduction](lean/Compression.lean) · [Choix des observations](lean/MenuCriterion.lean)
2. **Calcul.** Avec un mode de référence toujours autorisé, l’exactitude robuste dépend aussi de l’expressivité des programmes et de la stabilité entre modes. Le coût de l’arbre de formules compte des portes logiques, pas des jetons. [Modes](lean/Robust.lean) · [Calibrage](lean/Calibration.lean) · [Seuil](lean/Results.lean)
3. **Intégration.** Deux bits internes suffisent à restituer un troisième bit externe dans les quatre états synchronisés. Inclure les états initiaux non synchronisés change le résultat. Un historique complet diffère également de la dernière lecture. [Rétroaction](lean/Feedback.lean) · [Historique](lean/History.lean) · [Avenir ouvert](lean/Horizon.lean)
4. **Limite causale.** Toutes les lectures viennent du cône passé. Si une valeur initiale peut varier seule au-delà du rayon causal et si sa différence subsiste, l’état local peut être identique alors que l’extérieur diffère encore. On ne suppose pas l’angle mort. [Propagation](lean/CausalCone.lean) · [Théorème](lean/PhysicalBoundary.lean#L88)

## Portée des conclusions

Le critère exact de rayon suppose des configurations initiales libres, au moins deux valeurs par site, une évolution globale injective et l’accès au cône entier. Plus généralement, il faut et il suffit que la région initiale d’influence détermine le présent. Les [cas corrélés ou avec effacement](lean/LineWorld.lean) montrent pourquoi la vitesse finie seule ne suffit pas. Pour N configurations indiscernables dans le cône mais distinctes au présent, un message supplémentaire doit pouvoir prendre au moins N valeurs. [Borne](lean/SideInformation.lean)

Le [théorème sur les signaux](lean/IncomingWave.lean) couvre aussi un passé sans début. Le calcul sur l’équation des ondes de la section 13 est un exemple analytique distinct. Une application à tous les humains, aux IA ou à l’univers réel demanderait une justification indépendante.

## Sources et vérification

Ces archives sont cumulatives. La v1.3.0 conserve 149 déclarations et en ajoute 182, soit 331. La v1.3.1 en ajoute 38, soit 369. La preuve de dénombrement est réutilisée.

| Étude | Modules ajoutés | Déclarations ajoutées | Comparaison finie |
|---|---:|---:|---|
| [Questions](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Four-Only.zip) | 3 | 24 | [Capteurs](checks/questions.py) |
| [Observateur](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Observer.zip) | 7 | 71 | [Modes et portes](checks/observer.py) |
| [Intégration](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Embedding.zip) | 5 | 44 | [États couplés](checks/embedding.py) |
| [Synchronisation](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Sync.zip) | 6 | 43 | [Anneaux et étiquettes](checks/sync.py) |

[v1.3.0 · SHA-256](SOURCES.json) · [Lean](../study/RCCRounds.lean#L33) · [v1.3.0](INDEX.md)

[Déclarations](../scope/INDEX.md) · [Axiomes](../scope/evidence/axioms.json) · [Dépendances](../scope/evidence/kernel.json) · [Journal](../scope/evidence/verification.txt)

[Code : MIT](../LICENSE) · [Rapport : CC BY 4.0](../REUSE.md) · [Citation](../CITATION.cff) · [BibTeX](../references.bib)
