module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_path_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_scheme_path_square.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
local notation "E[" X "]" => normalChartEtaleModule X
local notation "C[" f "]" => normalChartEtaleModulePullbackComparison f
local notation "D[" A "]" => schemeStack_isDeligneMumford A
local notation "S[" f "]" => schemeStackMap f
local notation "P[" f ", " A ", " B "]" => dmModulePullback (S[f]) (D[B]) (D[A])

/-- Transport as a component of an equality of the induced functors. -/
theorem schemePathTransport_component {A D : Scheme.{0}} (l r : A ⟶ D) (h : l = r) (M : D.Modules) :
    (E[A]).map ((Scheme.Modules.pullbackCongr h).hom.app M) ≫ (C[r]).hom.app M =
      (C[l]).hom.app M ≫ (eqToIso (congrArg (fun a : A ⟶ D => Sheaf.modulePullback.{1} _ _
        (inducedEtaleRingedToposMorphism (S[a]) (D[D]) (D[A]))) h)).hom.app ((E[D]).obj M) := by
  cases h
  change (E[A]).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

unseal dmModulePullback in
/-- The realization of the path change in a scheme diagram commutes with the
change of path on the corresponding diagram of Deligne–Mumford stacks. -/
theorem schemePathSquare_dm {A B C D : Scheme.{0}}
    (f : A ⟶ B) (g : B ⟶ D) (t : A ⟶ C) (k : C ⟶ D)
    (h : f ≫ g = t ≫ k) (m : (S[f]).vcomp (S[g]) = (S[t]).vcomp (S[k])) (M : D.Modules) :
    (E[A]).map ((Scheme.Modules.pullbackComp f g).hom.app M ≫
        (Scheme.Modules.pullbackCongr h).hom.app M ≫
        (Scheme.Modules.pullbackComp t k).inv.app M) ≫
      (C[t]).hom.app ((Scheme.Modules.pullback k).obj M) ≫
      (P[t, A, C]).map ((C[k]).hom.app M) =
    (C[f]).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (P[f, A, B]).map ((C[g]).hom.app M) ≫
      (dmModulePullbackComp (S[f]) (S[g]) (D[A]) (D[B]) (D[D]) ≪≫
        dmModulePullbackCongr (D[D]) (D[A]) m ≪≫
        (dmModulePullbackComp (S[t]) (S[k]) (D[A]) (D[C]) (D[D])).symm).hom.app ((E[D]).obj M) := by
  have comp := schemePathSquare_of_transport f g t k M _ _
    (schemePathTransport_component (f ≫ g) (t ≫ k) h M)
  rw [schemeStackPullbackSquare f g t k h m]
  exact comp

end HodgeAtoms.Stack
