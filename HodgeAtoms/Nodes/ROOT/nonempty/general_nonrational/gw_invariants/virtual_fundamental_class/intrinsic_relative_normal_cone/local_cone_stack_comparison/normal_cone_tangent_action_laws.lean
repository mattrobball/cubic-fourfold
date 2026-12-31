module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_normal_cone_degree_one_embedding
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.InternalHom

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped Bicategory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "Act" a:arg v:arg c:arg => Limits.prod.lift v c ≫ a

local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

open AddMonObj in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The fppf formulation of translation, scaling and the action laws on a graded normal cone,
for a fixed comparison `e` from the graded-ideal normal cone to the glued relative spectrum
and a degree-one restriction map `j` with its chart characterization. -/
@[blueprint "normal_cone_tangent_action_laws"]
def IsNormalConeTangentAction
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (e : (Over.mk i.normalConeToBase : Over U) ≅ Over.mk
      (pullback.snd
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i))
    (j : yoneda.obj (Over.mk i.normalConeToBase) ⟶
      LinearForms i.conormal.obj (UnitModule U))
    (W : FiniteLocallyFreeSheaf U) (d : i.conormal.obj ⟶ W.obj)
    (act : Total (FiniteLocallyFreeSheaf.dual W) ⨯ (Over.mk i.normalConeToBase) ⟶ (Over.mk i.normalConeToBase)) : Prop :=
  let C := (Over.mk i.normalConeToBase)
  let F := FiniteLocallyFreeSheaf.dual W
  let E := Total F
  let A := (pullbackSectionsPresheaf U).obj F
  let eTotal := (totalSpaceHomIso U).app F
  letI : AddGrpObj E := addGrpObjTotalSpaceScheme F
  let B := LinearForms i.conormal.obj (UnitModule U)
  let jAt := fun (T : Over U) (c : T ⟶ C) =>
    show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
      j.app (op T) c
  let δ := fun (T : Over U) (v : A.obj (op T)) =>
    show (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) from
    (PB T).map d ≫ totalSpaceDualHomEquiv W T (eTotal.inv.app (op T) v) ≫
      (Scheme.Modules.pullbackObjUnitIso T.hom).inv
  let line := Over.mk (𝔸(PUnit.{u + 1}; U) ↘ U)
  let linePt := fun (T : Over U) (r : Γ(T.left, ⊤)) =>
    Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{u + 1} => r))
      (AffineSpace.homOfVector_over _ _)
  let scalarV := fun (T : Over U) (r : Γ(T.left, ⊤)) (v : T ⟶ E) =>
    eTotal.inv.app (op T) (eTotal.hom.app (op T) v ≫ Scheme.Modules.globalSectionsSmul _ r)
  -- The scheme site is the big flat slice identified by flatSlice_ringedSchemeSite.
  let J := Scheme.fppfTopology.over U
  IsNormalConeDegreeOneEmbedding i e j ∧
  Presheaf.IsSheaf J A ∧
  Presheaf.IsSheaf J B ∧
  Presheaf.IsSheaf J (yoneda.obj C) ∧
  (∀ {T T' : Over U} (u : T' ⟶ T)
      (s t : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U))
      (r : Γ(T.left, ⊤)),
    let bMap := fun (x : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U)) =>
      show (PB T').obj i.conormal.obj ⟶ (PB T').obj (UnitModule U) from
        B.map u.op x
    bMap (s + t) = bMap s + bMap t ∧
    bMap (s ≫ Scheme.Modules.globalSectionsSmul _ r) =
      bMap s ≫ Scheme.Modules.globalSectionsSmul _ (u.left.appTop r)) ∧
  (∃ δ' : A ⟶ B, ∀ (T : Over U)
      (v w : UnitModule T.left ⟶ (PB T).obj F.obj) (r : Γ(T.left, ⊤)),
    δ'.app (op T) v = δ T v ∧
    δ T (v + w) = δ T v + δ T w ∧
    δ T (v ≫ Scheme.Modules.globalSectionsSmul _ r) =
      δ T v ≫ Scheme.Modules.globalSectionsSmul _ r) ∧
  ∃ (vertex : Over.mk (𝟙 U) ⟶ C) (γ : line ⨯ C ⟶ C),
    (∀ (T : Over U) (c : T ⟶ C) (r : Γ(T.left, ⊤)),
      jAt T (Act γ (linePt T r) c) = jAt T c ≫ Scheme.Modules.globalSectionsSmul _ r) ∧
    jAt (Over.mk (𝟙 U)) vertex = 0 ∧
    Mono j ∧
    (∀ (T : Over U) (v : T ⟶ E) (c : T ⟶ C),
      jAt T (Act act v c) = δ T (eTotal.hom.app (op T) v) + jAt T c) ∧
    (∀ (T : Over U) (v w : T ⟶ E) (c : T ⟶ C) (r : Γ(T.left, ⊤)),
      Act act (0 : T ⟶ E) c = c ∧
      Act act (v + w) c = Act act v (Act act w c) ∧
      Act γ (linePt T r) (Act act v c) =
        Act act (scalarV T r v) (Act γ (linePt T r) c)) ∧
    ∀ act' : E ⨯ C ⟶ C,
      (∀ (T : Over U) (v : T ⟶ E) (c : T ⟶ C),
        jAt T (Act act' v c) = δ T (eTotal.hom.app (op T) v) + jAt T c) →
      act' = act

end HodgeAtoms.Stack
