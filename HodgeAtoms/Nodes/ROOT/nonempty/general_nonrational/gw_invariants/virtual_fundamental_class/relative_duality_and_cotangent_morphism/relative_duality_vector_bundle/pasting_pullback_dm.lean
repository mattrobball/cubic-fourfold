module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pasting_pullback_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pasting_mates_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.hcomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

public noncomputable section

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

/-- The outer comparison of two composable 2-cartesian squares of Deligne–Mumford stacks is the
paste of the inner comparisons, for the derived pullback functors. The hypothesis is the defining
equation of the outer square's 2-cell as the pasted horizontal composite. This is the outer-pasting
coherence law in the shape required by `HodgeAtoms.pastingPullbackGeneral`. -/
theorem dmEtaleDerivedPastingOuter
    {X S Y T Z W : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hZ : IsDeligneMumford Z)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {g : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; i ≫ k, r; f, j ≫ g])
    [IsIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)]
    (hpast : cartesianSquareCell outer =
      asIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)) :
    dmEtaleDerivedTwoMorphism hS hZ (cartesianSquareCell outer) =
      dmEtaleDerivedTwoMorphism hS hZ (Bicategory.associator i k f) ≪≫
        dmEtaleDerivedTwoMorphism hS hZ
          (Bicategory.whiskerLeftIso i (cartesianSquareCell sq₁)) ≪≫
        (dmEtaleDerivedTwoMorphism hS hZ (Bicategory.associator i q g)).symm ≪≫
        dmEtaleDerivedTwoMorphism hS hZ
          (Bicategory.whiskerRightIso (cartesianSquareCell sq₂) g) ≪≫
        dmEtaleDerivedTwoMorphism hS hZ (Bicategory.associator r j g) := by
  have hsymm : ∀ {f' g' : Z.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
      (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := S.toSchPseudofunctor)) f' g'),
      dmEtaleDerivedTwoMorphism hS hZ a.symm =
        (dmEtaleDerivedTwoMorphism hS hZ a).symm := by
    intro f' g' a
    have hrefl : dmEtaleDerivedTwoMorphism hS hZ (Iso.refl f') = Iso.refl _ := by
      have h := dmEtaleDerivedPullbackVerticalComposition hS hZ
        (Iso.refl f') (Iso.refl f')
      simp only [Iso.refl_trans] at h
      apply Iso.ext
      have hh := congrArg Iso.hom h
      simp only [Iso.trans_hom, Iso.refl_hom] at hh ⊢
      exact (cancel_mono _).mp (by simpa using hh.symm)
    have hcomp : dmEtaleDerivedTwoMorphism hS hZ a ≪≫
        dmEtaleDerivedTwoMorphism hS hZ a.symm = Iso.refl _ := by
      rw [← dmEtaleDerivedPullbackVerticalComposition hS hZ a a.symm,
        show a ≪≫ a.symm = Iso.refl _ from Iso.ext (Iso.hom_inv_id a), hrefl]
    apply Iso.ext
    have hh := congrArg Iso.hom hcomp
    simp only [Iso.trans_hom, Iso.refl_hom] at hh
    simp only [Iso.symm_hom]
    calc (dmEtaleDerivedTwoMorphism hS hZ a.symm).hom =
          (dmEtaleDerivedTwoMorphism hS hZ a).inv ≫
            ((dmEtaleDerivedTwoMorphism hS hZ a).hom ≫
              (dmEtaleDerivedTwoMorphism hS hZ a.symm).hom) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (dmEtaleDerivedTwoMorphism hS hZ a).inv := by
          rw [hh, Category.comp_id]
  rw [hpast,
    rightAdjointSquare_hcomp_iso_paste (cartesianSquareCell sq₁) (cartesianSquareCell sq₂)
      (by infer_instance)]
  simp only [dmEtaleDerivedPullbackVerticalComposition, hsymm]

/-- Whiskering compatibility for the section cells of the first square, in the shape required by
`HodgeAtoms.pastingPullbackGeneral`. -/
theorem dmEtaleDerivedPastingWhiskerOne
    {X S Y T Z : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {g : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g]) :
    dmEtaleDerivedTwoMorphism hS hZ
        (Bicategory.whiskerLeftIso i (cartesianSquareCell sq₁)) ≪≫
      dmDerivedPullbackCompIso (q ≫ g) i hS hY hZ =
    dmDerivedPullbackCompIso (k ≫ f) i hS hY hZ ≪≫
      Functor.isoWhiskerRight (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq₁))
        (dmStackDerivedPullback i hY hZ) := by
  have hrefl : ∀ {X' Y' : StackInGroupoids.{u}} (hX' : IsDeligneMumford X')
      (hY' : IsDeligneMumford Y') (f' : Y'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor),
      dmEtaleDerivedTwoMorphism hX' hY' (Iso.refl f') = Iso.refl _ := by
    intro X' Y' hX' hY' f'
    have h := dmEtaleDerivedPullbackVerticalComposition hX' hY'
      (Iso.refl f') (Iso.refl f')
    simp only [Iso.refl_trans] at h
    apply Iso.ext
    have hh := congrArg Iso.hom h
    simp only [Iso.trans_hom, Iso.refl_hom] at hh ⊢
    exact (cancel_mono _).mp (by simpa using hh.symm)
  have hwr : Bicategory.whiskerRightIso (Iso.refl i) (q ≫ g) = Iso.refl _ :=
    Iso.ext (Bicategory.id_whiskerRight _ _)
  have hwl : dmEtaleDerivedTwoMorphism hS hZ
      (Bicategory.whiskerRightIso (Iso.refl i) (q ≫ g)) = Iso.refl _ := by
    rw [hwr]
    exact hrefl hS hZ (i ≫ (q ≫ g))
  have h3 : Functor.isoWhiskerLeft (dmStackDerivedPullback (q ≫ g) hS hY)
      (dmEtaleDerivedTwoMorphism hY hZ (Iso.refl i)) = Iso.refl _ := by
    rw [hrefl hY hZ i]
    exact Functor.isoWhiskerLeft_refl _ _
  have hmain := dmEtaleDerivedPullbackWhiskering hS hY hZ (cartesianSquareCell sq₁) (Iso.refl i)
  rw [dmEtaleDerivedPullbackVerticalComposition hS hZ, hwl, Iso.trans_refl,
    h3, Iso.trans_refl] at hmain
  exact hmain

/-- Whiskering compatibility for the section cells of the second square, in the shape required by
`HodgeAtoms.pastingPullbackGeneral`. -/
theorem dmEtaleDerivedPastingWhiskerTwo
    {S T Y W Z : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) (hZ : IsDeligneMumford Z)
    {g : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j]) :
    dmEtaleDerivedTwoMorphism hS hZ
        (Bicategory.whiskerRightIso (cartesianSquareCell sq₂) g) ≪≫
      dmDerivedPullbackCompIso g (r ≫ j) hS hT hZ =
    dmDerivedPullbackCompIso g (i ≫ q) hS hT hZ ≪≫
      Functor.isoWhiskerLeft (dmStackDerivedPullback g hS hT)
        (dmEtaleDerivedTwoMorphism hT hZ (cartesianSquareCell sq₂)) := by
  have hrefl : ∀ {X' Y' : StackInGroupoids.{u}} (hX' : IsDeligneMumford X')
      (hY' : IsDeligneMumford Y') (f' : Y'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor),
      dmEtaleDerivedTwoMorphism hX' hY' (Iso.refl f') = Iso.refl _ := by
    intro X' Y' hX' hY' f'
    have h := dmEtaleDerivedPullbackVerticalComposition hX' hY'
      (Iso.refl f') (Iso.refl f')
    simp only [Iso.refl_trans] at h
    apply Iso.ext
    have hh := congrArg Iso.hom h
    simp only [Iso.trans_hom, Iso.refl_hom] at hh ⊢
    exact (cancel_mono _).mp (by simpa using hh.symm)
  have hwr : Bicategory.whiskerLeftIso (i ≫ q) (Iso.refl g) = Iso.refl _ :=
    Iso.ext (Bicategory.whiskerLeft_id _ _)
  have hwl : dmEtaleDerivedTwoMorphism hS hZ
      (Bicategory.whiskerLeftIso (i ≫ q) (Iso.refl g)) = Iso.refl _ := by
    rw [hwr]
    exact hrefl hS hZ ((i ≫ q) ≫ g)
  have h3 : Functor.isoWhiskerRight (dmEtaleDerivedTwoMorphism hS hT (Iso.refl g))
      (dmStackDerivedPullback (i ≫ q) hT hZ) = Iso.refl _ := by
    rw [hrefl hS hT g]
    exact Functor.isoWhiskerRight_refl _ _
  have hmain := dmEtaleDerivedPullbackWhiskering hS hT hZ (Iso.refl g) (cartesianSquareCell sq₂)
  rw [dmEtaleDerivedPullbackVerticalComposition hS hZ, hwl, Iso.refl_trans,
    h3, Iso.refl_trans] at hmain
  exact hmain

/-- Associativity of the derived pullback comparisons along the curve chain of the outer square,
in the shape required by `HodgeAtoms.pastingPullbackGeneral`. -/
theorem dmEtaleDerivedPastingAssocOne
    {X S Y Z : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} :
    dmEtaleDerivedTwoMorphism hS hZ (Bicategory.associator i k f) ≪≫
        dmDerivedPullbackCompIso (k ≫ f) i hS hY hZ ≪≫
        Functor.isoWhiskerRight (dmDerivedPullbackCompIso f k hS hX hY)
          (dmStackDerivedPullback i hY hZ) =
      dmDerivedPullbackCompIso f (i ≫ k) hS hX hZ ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (dmDerivedPullbackCompIso k i hX hY hZ) := by
  have h := dmEtaleDerivedPullbackAssociativity hS hX hY hZ f k i
  have key : Functor.associator
      (dmStackDerivedPullback f hS hX) (dmStackDerivedPullback k hX hY)
      (dmStackDerivedPullback i hY hZ) = Iso.refl _ := rfl
  rw [key, Iso.trans_refl] at h
  exact h

/-- Associativity of the derived pullback comparisons along the middle chain of the outer square,
in the shape required by `HodgeAtoms.pastingPullbackGeneral`. -/
theorem dmEtaleDerivedPastingAssocTwo
    {S T Y Z : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z)
    {g : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} :
    dmEtaleDerivedTwoMorphism hS hZ (Bicategory.associator i q g) ≪≫
        dmDerivedPullbackCompIso (q ≫ g) i hS hY hZ ≪≫
        Functor.isoWhiskerRight (dmDerivedPullbackCompIso g q hS hT hY)
          (dmStackDerivedPullback i hY hZ) =
      dmDerivedPullbackCompIso g (i ≫ q) hS hT hZ ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback g hS hT)
          (dmDerivedPullbackCompIso q i hT hY hZ) := by
  have h := dmEtaleDerivedPullbackAssociativity hS hT hY hZ g q i
  have key : Functor.associator
      (dmStackDerivedPullback g hS hT) (dmStackDerivedPullback q hT hY)
      (dmStackDerivedPullback i hY hZ) = Iso.refl _ := rfl
  rw [key, Iso.trans_refl] at h
  exact h

/-- Associativity of the derived pullback comparisons along the base chain of the outer square,
in the shape required by `HodgeAtoms.pastingPullbackGeneral`. -/
theorem dmEtaleDerivedPastingAssocThree
    {S T W Z : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) (hW : IsDeligneMumford W)
    (hZ : IsDeligneMumford Z)
    {g : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor} :
    dmEtaleDerivedTwoMorphism hS hZ (Bicategory.associator r j g) ≪≫
        dmDerivedPullbackCompIso (j ≫ g) r hS hW hZ ≪≫
        Functor.isoWhiskerRight (dmDerivedPullbackCompIso g j hS hT hW)
          (dmStackDerivedPullback r hW hZ) =
      dmDerivedPullbackCompIso g (r ≫ j) hS hT hZ ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback g hS hT)
          (dmDerivedPullbackCompIso j r hT hW hZ) := by
  have h := dmEtaleDerivedPullbackAssociativity hS hT hW hZ g j r
  have key : Functor.associator
      (dmStackDerivedPullback g hS hT) (dmStackDerivedPullback j hT hW)
      (dmStackDerivedPullback r hW hZ) = Iso.refl _ := rfl
  rw [key, Iso.trans_refl] at h
  exact h

/-- The pasted 2-cell coherence equation for the derived pullback functors of Deligne–Mumford
stacks, instantiated from `HodgeAtoms.pastingPullbackGeneral` with the composite-comparison
isomorphisms and the two 2-cartesian squares. This is the pasting identity consumed by the
outer-square case of relative duality and cotangent morphism descent. -/
theorem dmEtaleDerivedPasting
    {X S Y T Z W : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {g : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; i ≫ k, r; f, j ≫ g])
    [IsIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
      (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)]
    (hpast : cartesianSquareCell outer =
      asIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell sq₁).hom (cartesianSquareCell sq₂).hom)) :
    (dmDerivedPullbackCompIso (j ≫ g) r hS hW hZ).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hZ (cartesianSquareCell outer)).symm ≪≫
        dmDerivedPullbackCompIso f (i ≫ k) hS hX hZ =
      Functor.isoWhiskerRight (dmDerivedPullbackCompIso g j hS hT hW)
          (dmStackDerivedPullback r hW hZ) ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback g hS hT)
          ((dmDerivedPullbackCompIso j r hT hW hZ).symm ≪≫
            (dmEtaleDerivedTwoMorphism hT hZ (cartesianSquareCell sq₂)).symm ≪≫
            dmDerivedPullbackCompIso q i hT hY hZ) ≪≫
        Functor.isoWhiskerRight
          ((dmDerivedPullbackCompIso g q hS hT hY).symm ≪≫
            (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq₁)).symm ≪≫
            dmDerivedPullbackCompIso f k hS hX hY)
          (dmStackDerivedPullback i hY hZ) ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (dmDerivedPullbackCompIso k i hX hY hZ).symm :=
  pastingPullbackGeneral
    (dmStackDerivedPullback f hS hX) (dmStackDerivedPullback g hS hT)
    (dmStackDerivedPullback q hT hY) (dmStackDerivedPullback j hT hW)
    (dmStackDerivedPullback r hW hZ) (dmStackDerivedPullback k hX hY)
    (dmStackDerivedPullback i hY hZ)
    (dmStackDerivedPullback (q ≫ g) hS hY) (dmStackDerivedPullback (k ≫ f) hS hY)
    (dmStackDerivedPullback (r ≫ j) hT hZ) (dmStackDerivedPullback (i ≫ q) hT hZ)
    (dmStackDerivedPullback (j ≫ g) hS hW) (dmStackDerivedPullback (i ≫ k) hX hZ)
    (dmStackDerivedPullback (r ≫ (j ≫ g)) hS hZ) (dmStackDerivedPullback ((i ≫ k) ≫ f) hS hZ)
    (dmStackDerivedPullback (i ≫ (k ≫ f)) hS hZ) (dmStackDerivedPullback (i ≫ (q ≫ g)) hS hZ)
    (dmStackDerivedPullback ((i ≫ q) ≫ g) hS hZ) (dmStackDerivedPullback ((r ≫ j) ≫ g) hS hZ)
    (dmDerivedPullbackCompIso g j hS hT hW)
    (dmDerivedPullbackCompIso k i hX hY hZ)
    (dmDerivedPullbackCompIso g q hS hT hY)
    (dmDerivedPullbackCompIso f k hS hX hY)
    (dmDerivedPullbackCompIso j r hT hW hZ)
    (dmDerivedPullbackCompIso q i hT hY hZ)
    (dmDerivedPullbackCompIso (j ≫ g) r hS hW hZ)
    (dmDerivedPullbackCompIso f (i ≫ k) hS hX hZ)
    (dmDerivedPullbackCompIso g (r ≫ j) hS hT hZ)
    (dmDerivedPullbackCompIso g (i ≫ q) hS hT hZ)
    (dmDerivedPullbackCompIso (k ≫ f) i hS hY hZ)
    (dmDerivedPullbackCompIso (q ≫ g) i hS hY hZ)
    (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq₁))
    (dmEtaleDerivedTwoMorphism hT hZ (cartesianSquareCell sq₂))
    (dmEtaleDerivedTwoMorphism hS hZ (cartesianSquareCell outer))
    (dmEtaleDerivedTwoMorphism hS hZ (Bicategory.associator i k f))
    (dmEtaleDerivedTwoMorphism hS hZ (Bicategory.whiskerLeftIso i (cartesianSquareCell sq₁)))
    (dmEtaleDerivedTwoMorphism hS hZ (Bicategory.associator i q g))
    (dmEtaleDerivedTwoMorphism hS hZ (Bicategory.whiskerRightIso (cartesianSquareCell sq₂) g))
    (dmEtaleDerivedTwoMorphism hS hZ (Bicategory.associator r j g))
    (dmEtaleDerivedPastingOuter hS hZ f sq₁ sq₂ outer hpast)
    (dmEtaleDerivedPastingWhiskerOne hS hY hZ f sq₁)
    (dmEtaleDerivedPastingWhiskerTwo hS hT hZ sq₂)
    (dmEtaleDerivedPastingAssocOne hS hX hY hZ f)
    (dmEtaleDerivedPastingAssocTwo hS hT hY hZ)
    (dmEtaleDerivedPastingAssocThree hS hT hW hZ)

/-- The mate of the pasted 2-cell, read at one object, for the derived pullback
adjunctions of Deligne–Mumford stacks, instantiated from `HodgeAtoms.mateEquiv_vpaste_app`.
This is the mate-side pasting identity consumed by the outer-square case of relative
duality and cotangent morphism descent. -/
theorem dmEtaleDerivedPastingMate
    {X S Y T Z W : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    {g : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (C : DerivedCategory.{u + 1} (Mod[X])) :
    (CategoryTheory.mateEquiv
      (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
      (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism r hW hZ)).derivedAdj
      (Functor.whiskerRight (dmDerivedPullbackCompIso g j hS hT hW).hom
          (dmStackDerivedPullback r hW hZ) ≫
        ((Functor.whiskerLeft (dmStackDerivedPullback g hS hT)
              ((dmDerivedPullbackCompIso j r hT hW hZ).symm ≪≫
                (dmEtaleDerivedTwoMorphism hT hZ (cartesianSquareCell sq₂)).symm ≪≫
                dmDerivedPullbackCompIso q i hT hY hZ).hom ≫
            Functor.whiskerRight
              ((dmDerivedPullbackCompIso g q hS hT hY).symm ≪≫
                (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq₁)).symm ≪≫
                dmDerivedPullbackCompIso f k hS hX hY).hom
              (dmStackDerivedPullback i hY hZ) :
            (dmStackDerivedPullback g hS hT ⋙ dmStackDerivedPullback j hT hW) ⋙
                dmStackDerivedPullback r hW hZ ⟶
              dmStackDerivedPullback f hS hX ⋙ dmStackDerivedPullback k hX hY ⋙
                dmStackDerivedPullback i hY hZ)) ≫
        Functor.whiskerLeft (dmStackDerivedPullback f hS hX)
          (dmDerivedPullbackCompIso k i hX hY hZ).inv)).app C =
      (dmDerivedPullbackCompIso g j hS hT hW).hom.app
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj C) ≫
        (dmStackDerivedPullback j hT hW).map
          ((CategoryTheory.mateEquiv
            (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction _ _
              (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
            (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction _ _
              (inducedEtaleRingedToposMorphism q hT hY)).derivedAdj
            ((dmDerivedPullbackCompIso g q hS hT hY).symm ≪≫
              (dmEtaleDerivedTwoMorphism hS hY (cartesianSquareCell sq₁)).symm ≪≫
              dmDerivedPullbackCompIso f k hS hX hY).hom).app C) ≫
        (CategoryTheory.mateEquiv
          (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction _ _
            (inducedEtaleRingedToposMorphism q hT hY)).derivedAdj
          (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction _ _
            (inducedEtaleRingedToposMorphism r hW hZ)).derivedAdj
          ((dmDerivedPullbackCompIso j r hT hW hZ).symm ≪≫
            (dmEtaleDerivedTwoMorphism hT hZ (cartesianSquareCell sq₂)).symm ≪≫
            dmDerivedPullbackCompIso q i hT hY hZ).hom).app
          ((dmStackDerivedPullback k hX hY).obj C) ≫
        (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism r hW hZ)).map
          ((dmDerivedPullbackCompIso k i hX hY hZ).inv.app C) :=
  mateEquiv_vpaste_app _ _ _ _ _ _ _ C

end HodgeAtoms.Stack
