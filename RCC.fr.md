# RCC (Recursive Collapse Constraint)

[English](RCC.md) · [한국어](RCC.ko.md) · [简体中文](RCC.zh-CN.md) · [日本語](RCC.ja.md) · **Français**

[Accueil](README.fr.md) · [Article en anglais](paper/rcc.pdf) · [Théorie RCC · Q1–Q7](scope/README.md)

## Comment une hypothèse devient-elle une preuve ?

Un agent du service client voit une demande de paiement et note « Payé ». Plus tard, il cite sa note pour confirmer le règlement. La deuxième décision dépend de la première réponse, sans observation nouvelle. RCC étudie ce mécanisme récursif par lequel un jugement provisoire peut conduire à une décision sans fondement suffisant.

Donnons maintenant un reçu à l’agent. Vérifier le reçu et savoir quelle facture chercher sont deux compétences différentes. La compression peut préserver la première et faire perdre la seconde.

## Les quatre conditions dans le modèle formel

| Condition théorique | Critère mathématique retenu dans l’étude |
|---|---|
| Opacité interne | Une propriété interne peut différer entre deux situations donnant la même observation. |
| Observation extérieure limitée | Une propriété extérieure peut différer malgré des observations identiques. |
| Points de vue locaux | Les observations ne permettent pas de reconstituer l’état complet. La règle reçoit seulement la question et les observations. |
| Pression à prédire dans l’incertitude | Dans le modèle de décision forcée, la règle doit trancher sans pouvoir s’abstenir. |

Le point de vue comprend les documents, résultats des outils et éléments de l’historique effectivement accessibles au moment de décider. Ces quatre conditions ne sont pas des axiomes mathématiques indépendants. Il suffit qu’une propriété soit cachée en ce sens pour exclure un décodeur de l’état complet. Une tâche particulière peut toutefois rester soluble si cette propriété n’influe pas sur sa réponse. [Définitions et contre-exemple](audit/RCCPremises.lean)

## Une condition pour une conclusion précise

Réunissons les canaux qu’il est réellement possible d’utiliser ensemble. Deux énoncés se ressemblent, mais sont distincts :

- Chaque canal laisse une paire de situations indiscernables, différente éventuellement selon le canal.
- **Une même paire de situations distinctes reste indiscernable sur tous les canaux.** C’est la condition proposée par RCC.

Un capteur indique le premier de deux bits, un autre le second. Chacun est incomplet, mais ensemble ils restituent la paire. Si on ne peut choisir qu’un capteur, aucun ne permet de toujours dire si les bits sont égaux. [Preuve sur le choix des observations](boundary/lean/MenuCriterion.lean)

Pour une observation fixée et des fonctions mathématiques sans restriction, l’existence d’un angle mort commun équivaut à l’impossibilité de répondre correctement à toutes les questions binaires dans toutes les situations. Il suffit de poser une question qui distingue les deux états. À l’inverse, si les observations identifient chaque état, on peut mathématiquement le reconstituer puis répondre. Cela ne garantit pas un programme efficace. Les quatre conditions formelles impliquent l’angle mort, qui n’impose pas à lui seul de trancher. [Preuve et contre-exemple à la réciproque](boundary/lean/Compression.lean)

Faire partie du système ne suffit pas. Un [dispositif à rétroaction](boundary/lean/Feedback.lean) reconstitue tous les états admissibles après synchronisation. Dans le [modèle causal](boundary/lean/PhysicalBoundary.lean), la valeur initiale d’un site distant peut varier seule. Si la différence subsiste mais que le signal n’est pas encore parvenu à l’observateur, deux états présents distincts donnent le même passé observable. [Étude causale](boundary/README.fr.md)

## De RCC à REVAS

**REVAS** décide de conserver la réponse de référence ou de la remplacer avant de voir le verdict de l’évaluateur. Nous ajoutons l’objectif de protéger chaque réponse initialement juste.

1. Fixer la tâche, les situations admissibles, la réponse de référence, la réponse proposée et le critère de réussite.
2. Si seule la proposition est juste, il y a un gain possible. Si seule la référence est juste, il y a un risque de régression. Les autres cas sont neutres pour cet objectif.
3. Si un gain et un risque sont indiscernables, une règle déterministe doit faire le même choix dans les deux cas. Protéger toutes les bonnes réponses impose alors de conserver la référence.
4. Chercher une observation discriminante. Calculer davantage peut améliorer une implémentation, mais ne sépare pas deux entrées identiques.
5. Compter le coût de la recherche. L’emplacement, inutile une fois la preuve fournie, peut être décisif pour la retrouver. [Théorème de recherche active](study/RCCActive.lean)

La preuve compare les situations possibles pour établir quelles règles existent. Elle n’autorise pas une règle à consulter les réponses attendues en cours d’exécution et ne garantit pas la performance d’un vérificateur particulier.

## Erreur, effondrement et cause : trois constats distincts

Une erreur de calcul est possible même avec toutes les données. Une réponse juste peut s’appuyer sur une preuve inventée. Un conflit entre les réponses requises révèle une vulnérabilité ; lui attribuer une erreur précise demande des éléments supplémentaires. [Définitions des événements](fidelity/ONTOLOGY.md) · [Audit sémantique](SEMANTIC_FIDELITY_AUDIT.md) · [Preuves](fidelity/INDEX.md)

Les sept manifestations proposées sont l’hallucination, l’incertitude, l’incohérence locale, la dérive du raisonnement, la rupture de symétrie, les tentatives d’autocorrection et la mauvaise interprétation récursive. Ce sont des hypothèses comportementales, et non sept conséquences inévitables démontrées.

Dans un contre-exemple, le bit suivant peut toujours surprendre le prédicteur sur une trajectoire donnée, alors que la règle ne se trompe jamais plus d’une fois par trajectoire. La possibilité persistante d’une erreur n’en impose donc pas la répétition. [Impulsion unique](audit/RCCPremises.lean) · [Historiques infinis](audit/RCCRecurrence.lean)

[Fondements](audit/original/README.md) · [Hypothèses](audit/README.md) · [Étude](study/README.md) · [Essai local](experiments/route-memory/README.md) · [Événements](fidelity/ONTOLOGY.md) · [Contre-exemples](scope/COUNTERMODELS.md) · [Récurrence (anglais)](scope/README.md)

**Ben Bae · Lua (IA collaboratrice) · Omar AGI**

L’utilisation commerciale, la modification et la redistribution sont permises selon les conditions ci-dessous.

[Code : MIT](LICENSE) · [Rapport : CC BY 4.0](REUSE.md) · [Citation](CITATION.cff) · [BibTeX](references.bib)
