module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A Cartesian square over a scheme remains Cartesian when the base
is replaced by an equivalent stack and the two legs are identified. -/
theorem isTwoCartesianWithCell_of_thin_base {A B C W : StackInGroupoids.{u}} {S : Scheme.{u}}
    (top : StackInGroupoids.Hom A B) (left : StackInGroupoids.Hom A C)
    (z : StackInGroupoids.Hom B (schemeStack S))
    (π : StackInGroupoids.Hom C (schemeStack S))
    (f : StackInGroupoids.Hom B W) (s : StackInGroupoids.Hom W (schemeStack S))
    (hs : s.IsFiberwiseEquiv)
    (hz : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := B.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) z (f.vcomp s))
    (c : (top ≫ z : A.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ left ≫ π)
    (hc : IsTwoCartesianWithCell z π top left c)
    (b : StackInGroupoids.Hom C W)
    (hb : (b ≫ s : C.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ π)
    (cell : (top ≫ f : A.toSchPseudofunctor ⟶ W.toSchPseudofunctor) ≅ left ≫ b) :
    IsTwoCartesianWithCell f b top left cell := by
  have hs' : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, (s.app V).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hs T
  have thin (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {x y : (schemeStack S).toSchPseudofunctor.obj V} (p q : x ⟶ y) : p = q :=
    Discrete.hom_eq (X := x.down) (Y := y.down)
  obtain ⟨faith, full, ess⟩ := (isTwoCartesianWithCell_iff_points (A := A) (B := B) (C := C) (D := schemeStack S) (cell := c)).mp hc
  refine (isTwoCartesianWithCell_iff_points (A := A) (B := B) (C := C) (D := W) (cell := cell)).mpr ⟨faith, ?_, ?_⟩
  · intro V x y m n _
    exact full V x y m n (thin V _ _)
  · intro V x y θ
    obtain ⟨a, m, n, _⟩ := ess V x y
      (cellAt hz.hom V x ≫ (s.app V).toFunctor.map θ ≫ cellAt hb.hom V y)
    refine ⟨a, m, n, (s.app V).toFunctor.map_injective ?_⟩
    exact thin V _ _

/-- Replace a scheme base by a stack equivalent to it, keeping the chosen
stage map and lifting the other leg of the Cartesian square. -/
theorem exists_stageBaseLift {A B C W : StackInGroupoids.{u}} {S : Scheme.{u}}
    (top : StackInGroupoids.Hom A B) (left : StackInGroupoids.Hom A C)
    (z : StackInGroupoids.Hom B (schemeStack S))
    (π : StackInGroupoids.Hom C (schemeStack S))
    (f : StackInGroupoids.Hom B W) (s : StackInGroupoids.Hom W (schemeStack S))
    (hs : s.IsFiberwiseEquiv)
    (hz : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := B.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor)) z (f.vcomp s))
    (c : (top ≫ z : A.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ left ≫ π)
    (hc : IsTwoCartesianWithCell z π top left c)
    {P : BaseHomProperty.{u}} (hπ : IsRepresentableWith P π) :
    ∃ (b : StackInGroupoids.Hom C W)
      (_ : Nonempty ((b ≫ s : C.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ π))
      (cell : (top ≫ f : A.toSchPseudofunctor ⟶ W.toSchPseudofunctor) ≅ left ≫ b),
      IsRepresentableWith P b ∧ IsTwoCartesianWithCell f b top left cell := by
  have hs' : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, (s.app V).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hs T
  have hinv : ∃ r : (schemeStack S).toSchPseudofunctor ⟶ W.toSchPseudofunctor,
      Nonempty (𝟙 W.toSchPseudofunctor ≅ s ≫ r) ∧
      Nonempty (r ≫ s ≅ 𝟙 (schemeStack S).toSchPseudofunctor) := by
    let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence s
    exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  obtain ⟨r, ⟨unit⟩, ⟨counit⟩⟩ := hinv
  let b : StackInGroupoids.Hom C W := π.vcomp r
  let hb : (b ≫ s : C.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ π :=
    (Bicategory.associator (B := SchPseudofunctor.{u}) π r s) ≪≫
      whiskerLeftIso π counit ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{u}) π
  let cell : (top ≫ f : A.toSchPseudofunctor ⟶ W.toSchPseudofunctor) ≅ left ≫ b :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (top.vcomp f)).symm ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{u}) (top.vcomp f) unit ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) (top.vcomp f) s r).symm ≪≫
      whiskerRightIso (B := SchPseudofunctor.{u}) ((Bicategory.associator (B := SchPseudofunctor.{u}) top f s) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{u}) top hz.symm ≪≫ c) r ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) left π r
  refine ⟨b, ⟨hb⟩, cell,
    isRepresentableWith_of_postcomp_fiberwiseEquiv (X := C) (Y := W) (Z := schemeStack S) b s hs
    (isRepresentableWith_of_iso hb.symm hπ), ?_⟩
  exact isTwoCartesianWithCell_of_thin_base top left z π f s hs hz c hc b hb cell

end HodgeAtoms.Stack
