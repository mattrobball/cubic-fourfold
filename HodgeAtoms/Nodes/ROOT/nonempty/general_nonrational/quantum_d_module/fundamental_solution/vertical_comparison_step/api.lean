module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_dm_path.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_path_naturality
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Nodes.Concepts
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
local notation "P[" f ", " A ", " B "]" => dmModulePullback (S[f]) (D[B]) (D[A])
local notation "E[" A "]" => normalChartEtaleModule A
local notation "C[" f "]" => normalChartEtaleModulePullbackComparison f
set_option quotPrecheck false in
local notation "Ω[" A ", " B ", " p "]" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism (S[p]) (D[A]) (D[B])).structureMap).1

variable (M : schemeEtaleDifferentialModel) {A B U V : Scheme.{0}}
    (p : U ⟶ B) (s : B ⟶ U) (q : V ⟶ A) (t : A ⟶ V)
    (f : A ⟶ B) (g : V ⟶ U) (hp : g ≫ p = q ≫ f) (hs : t ≫ g = f ≫ s)

unseal dmModulePullback in
/-- Pulling a comparison of differentials along the marked sections respects
a change of chart, before transporting to the named section modules. -/
theorem schemeSectionComparison_step
    (mark : (S[f]).vcomp (S[s]) = (S[t]).vcomp (S[g])) :
    (dmModulePullbackComp (S[f]) (S[s]) (D[A]) (D[B]) (D[U]) ≪≫
      dmModulePullbackCongr (D[U]) (D[A]) mark ≪≫
      (dmModulePullbackComp (S[t]) (S[g]) (D[A]) (D[V]) (D[U])).symm).hom.app (Ω[B, U, p]) ≫
    (P[t, A, V]).map ((P[g, V, U]).map (M.comparison p).hom ≫ (C[g]).inv.app (gwCotangentΩ p) ≫
      (E[V]).map (gwDifferentialArrow p q f g hp) ≫ (M.comparison q).inv) ≫
    (P[t, A, V]).map (M.comparison q).hom ≫ (C[t]).inv.app (gwCotangentΩ q) =
    (P[f, A, B]).map ((P[s, B, U]).map (M.comparison p).hom ≫ (C[s]).inv.app (gwCotangentΩ p)) ≫
    (C[f]).inv.app ((Scheme.Modules.pullback s).obj (gwCotangentΩ p)) ≫
    (E[A]).map ((Scheme.Modules.pullbackComp f s).hom.app (gwCotangentΩ p) ≫
      (Scheme.Modules.pullbackCongr hs.symm).hom.app (gwCotangentΩ p) ≫
      (Scheme.Modules.pullbackComp t g).inv.app (gwCotangentΩ p)) ≫
    (E[A]).map ((Scheme.Modules.pullback t).map (gwDifferentialArrow p q f g hp)) := by
  let e := dmModulePullbackComp (S[f]) (S[s]) (D[A]) (D[B]) (D[U]) ≪≫
    dmModulePullbackCongr (D[U]) (D[A]) mark ≪≫
    (dmModulePullbackComp (S[t]) (S[g]) (D[A]) (D[V]) (D[U])).symm
  exact pullbackPath_naturality (P[f, A, B]) (P[t, A, V])
    ((P[s, B, U]).map (M.comparison p).hom) ((P[g, V, U]).map (M.comparison p).hom)
    ((C[s]).app (gwCotangentΩ p)) ((C[g]).app (gwCotangentΩ p)) (M.comparison q)
    ((C[f]).app ((Scheme.Modules.pullback s).obj (gwCotangentΩ p)))
    ((C[t]).app ((Scheme.Modules.pullback g).obj (gwCotangentΩ p)))
    ((C[t]).app (gwCotangentΩ q)) (e.hom.app _) (e.hom.app _) _
    ((E[V]).map (gwDifferentialArrow p q f g hp)) _
    (e.hom.naturality (M.comparison p).hom)
    (schemePathSquare_dm f s t g hs.symm mark (gwCotangentΩ p))
    ((C[t]).hom.naturality (gwDifferentialArrow p q f g hp))

end HodgeAtoms.Stack
