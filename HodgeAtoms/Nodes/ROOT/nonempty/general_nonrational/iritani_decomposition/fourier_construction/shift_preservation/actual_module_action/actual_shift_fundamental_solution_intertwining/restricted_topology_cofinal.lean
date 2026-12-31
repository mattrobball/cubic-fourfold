module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
public import TauCeti.CategoryTheory.Sites.Sieves.Basic
import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

universe u w v1 v2 u1 u2

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- If a Grothendieck topology on a base category has cofinal small covers, then its restricted
topology on the total category of a groupoid-valued pseudofunctor has cofinal small covers of the
same size. -/
theorem hasCofinalSmallCovers_restrictedTopology
    {𝒮 : Type u1} [Category.{v1} 𝒮]
    {F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat.{v2, u2}}
    (hF : ∀ S : 𝒮ᵒᵖ, IsGroupoid (F.obj ⟨S⟩))
    (J : GrothendieckTopology 𝒮) [GrothendieckTopology.HasCofinalSmallCovers.{w} J] :
    GrothendieckTopology.HasCofinalSmallCovers.{w}
      ((Pseudofunctor.CoGrothendieck.forget F).restrictedTopology J) := by
  refine ⟨fun U => ?_⟩
  obtain ⟨ι, Y, g, hg⟩ :=
    GrothendieckTopology.HasCofinalSmallCovers.exists_ofArrows_mem (J := J) U.base
  let V : ι → Pseudofunctor.CoGrothendieck F := fun i =>
    ⟨Y i, (F.map (g i).op.toLoc).toFunctor.obj U.fiber⟩
  let f : ∀ i, V i ⟶ U := fun i => ⟨g i, 𝟙 _⟩
  refine ⟨ι, V, f, fun R hR => ?_⟩
  let P := Pseudofunctor.CoGrothendieck.forget F
  let S := R.functorPushforward P
  have hS : S ∈ J U.base := totalCategory_functorPushforward_mem hF J hR
  have hsmall := hg S hS
  refine CategoryTheory.Functor.mem_restrictedTopology_of_functorPushforward_mem ?_
  rw [CategoryTheory.Sieve.functorPushforward_ofArrows]
  refine J.superset_covering ?_ hsmall
  rw [CategoryTheory.Sieve.ofArrows_le_iff]
  intro i
  have hmem : R (f i.1) := by
    have hSarrow := i.2
    simp only [S, CategoryTheory.Sieve.functorPushforward_apply,
      CategoryTheory.Presieve.functorPushforward, P] at hSarrow
    obtain ⟨Z, a, β, ha, hβeq⟩ := hSarrow
    have hβ : β ≫ a.base = (f i.1).base := by
      simp [f, hβeq]
    obtain ⟨b, -, hba⟩ := totalCategory_exists_lift hF (f i.1) a β hβ
    have hmem' : R (b ≫ a) := R.downward_closed ha b
    rwa [hba] at hmem'
  exact CategoryTheory.Sieve.ofArrows_mk (Y := fun j : {j : ι // R (f j)} => P.obj (V j))
    (f := fun j : {j : ι // R (f j)} => P.map (f j)) ⟨i.1, hmem⟩

/-- On the big fppf site of a stack in groupoids, abelian sheaves admit sheafification and
sheafification identifies locally bijective morphisms. -/
theorem restrictedTopology_hasSheafify_addCommGrp (W : StackInGroupoids.{u}) :
    let J := (Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology
    HasSheafify J AddCommGrpCat.{u} ∧ J.WEqualsLocallyBijective AddCommGrpCat.{u} := by
  intro J
  haveI hcof : GrothendieckTopology.HasCofinalSmallCovers.{u} J :=
    hasCofinalSmallCovers_restrictedTopology (F := W.toSchPseudofunctor)
      (J := Scheme.fppfTopology) (fun S => W.isGroupoid S.unop)
  haveI : ∀ U : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor,
      HasWeakSheafify (J.over U) (Type u) := fun U => inferInstance
  haveI : ∀ U : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor,
      (J.over U).WEqualsLocallyBijective (Type u) := fun U => inferInstance
  exact abelianSheafification_of_slices J

end HodgeAtoms.Stack
