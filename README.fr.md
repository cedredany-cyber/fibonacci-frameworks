# Combien de formes un seul jeu de barres permet-il ?

Daniel Kanaan · [Prépublication Fibonacci](https://hexagonmath.org/2612.11401v1) · [English](README.md)

La branche `palomar` isole un énoncé du théorème 1 et sa preuve en Lean. Elle ne modifie ni le manuscrit ni [l’archive d’origine](https://github.com/cedredany-cyber/fibonacci-frameworks/releases/tag/v1.0.0).

Pour chaque suite de scissions admise et chaque dimension $d ≥ 3$, on fixe le graphe ainsi construit et ses $N$ sommets étiquetés. Avec un même jeu de longueurs par graphe, le nombre maximal de réalisations réelles, régulières et injectives vaut $2^{N-d} F_{N-d}$. On identifie les translations et rotations. Deux images en miroir comptent séparément si ces mouvements ne permettent pas de les superposer.

Par exemple, dans l’espace, l’octaèdre donne un maximum de 16 classes. Après trois scissions, on atteint 512 classes. Les longueurs positives qui atteignent le maximum forment un ouvert non vide. Il existe même un choix de longueurs entières positives toutes distinctes.

## Ce que vérifie la cible

L’[énoncé](FibChallenge.lean) construit explicitement les arêtes et impose la métrique commune. Le fichier [solution](FibSolution.lean) donne sa preuve à partir du développement complet. La rigidité minimale et les conclusions sur les racines du système projectif figurent dans ce développement et restent en dehors de la cible. Aucune affirmation ne porte sur un maximum parmi tous les graphes.

Daniel Kanaan a conçu et dirigé la recherche. Sous sa direction, ChatGPT et Codex d’OpenAI ont élaboré les arguments, le code Lean et le manuscrit. Codex a préparé ce portage. La prépublication indique une compréhension humaine partielle. Aucune expertise humaine indépendante n’est revendiquée.

## Reproduction et droits

Voir les [instructions de contrôle](REPRODUCIBILITY.md). La présence des fichiers sur cette branche ne constitue pas un enregistrement Palomar.

© 2026 Daniel Kanaan. Le portage et sa documentation sont sous [CC BY-NC-SA 4.0](LICENSE). L’article conserve sa licence [HEX NOAI 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib-no-ai-training/1.0/). Les dépendances Lean et Mathlib conservent leurs licences propres.
