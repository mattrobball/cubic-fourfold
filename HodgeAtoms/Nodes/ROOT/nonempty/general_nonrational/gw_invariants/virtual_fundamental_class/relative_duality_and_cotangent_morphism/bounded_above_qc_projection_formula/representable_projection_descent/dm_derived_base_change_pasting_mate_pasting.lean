module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting_geometry_public.TwoFibreProductBaseChangeCoherence
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u w

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

@[blueprint "dm_derived_base_change_pasting_target"]
abbrev dmDerivedBaseChangePastingTarget
    {X S T U : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom T S) (h : StackInGroupoids.Hom U T)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hT : IsDeligneMumford T) (hU : IsDeligneMumford U) : Prop :=
    let P := twoFibreProductStack f g
    let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let Q := twoFibreProductStack q h
    let pQ : StackInGroupoids.Hom Q P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h
    let qQ : StackInGroupoids.Hom Q U := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h
    let k := h.vcomp g
    let V := twoFibreProductStack f k
    let pV : StackInGroupoids.Hom V X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k
    let qV : StackInGroupoids.Hom V U := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
    ∀ (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (hV : IsDeligneMumford V),
      ∃ c : TwoFibreProductBaseChangeCoherence.{u, u + 1, u, u + 1}
        (C := Scheme) (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor)
        (H := T.toSchPseudofunctor) (J := U.toSchPseudofunctor) f g h,
        let φ := inducedEtaleRingedToposMorphism f hS hX
        let hE := inducedEtaleRingedToposMorphism h hT hU
        let pE := inducedEtaleRingedToposMorphism p hX hP
        let pVE := inducedEtaleRingedToposMorphism pV hX hV
        let qVE := inducedEtaleRingedToposMorphism qV hU hV
        let qQE := inducedEtaleRingedToposMorphism qQ hU hQ
        let cg := dmEtaleDerivedTriangleComparison g h k (@Iso.refl _
          (Pseudofunctor.StrongTrans.homCategory
            (F := U.toSchPseudofunctor) (G := S.toSchPseudofunctor)) k) hT hS hU
        let cp := dmEtaleDerivedTriangleComparison pV c.equivalence.hom (pQ.vcomp p) c.firstProjection hV hX hQ ≪≫
          (dmEtaleDerivedTriangleComparison p pQ (pQ.vcomp p)
            (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
              (F := Q.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (pQ.vcomp p)) hP hX hQ).symm
        let cq := dmEtaleDerivedTriangleComparison qV c.equivalence.hom qQ c.secondProjection hV hU hQ
        let d := mateEquiv (derivedPullbackDirectImageAdjunction _ _ qVE).derivedAdj
          (derivedPullbackDirectImageAdjunction _ _ qQE).derivedAdj
          ((Functor.leftUnitor ((ringedToposTotalLeftPullback.{u + 1} _ _ qQE))).hom ≫ cq.inv)
        ∀ A : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet (X))),
          cg.hom.app ((unboundedTotalDirectImage φ).obj A) ≫
            (dmDerivedBaseChangeComparison f k hX hS hU hV).app A ≫
            d.app ((ringedToposTotalLeftPullback.{u + 1} _ _ pVE).obj A) ≫
              (unboundedTotalDirectImage qQE).map (cp.hom.app A) =
          (ringedToposTotalLeftPullback.{u + 1} _ _ hE).map
              ((dmDerivedBaseChangeComparison f g hX hS hT hP).app A) ≫
            (dmDerivedBaseChangeComparison q h hP hT hU hQ).app
              ((ringedToposTotalLeftPullback.{u + 1} _ _ pE).obj A)

/-- Abstract mate pasting: equality of the two pullback-side cells implies the
component formula for the four mates. -/
private theorem dmPastingMatesOfPullbackCells
    {S X T P U Q V : Type*} [Category S] [Category X] [Category T] [Category P]
    [Category U] [Category Q] [Category V]
    {f : S ⥤ X} {fR : X ⥤ S} (adjF : f ⊣ fR)
    {q : T ⥤ P} {qR : P ⥤ T} (adjQ : q ⊣ qR)
    {qV : U ⥤ V} {qVR : V ⥤ U} (adjQV : qV ⊣ qVR)
    {qQ : U ⥤ Q} {qQR : Q ⥤ U} (adjQQ : qQ ⊣ qQR)
    {g : S ⥤ T} {h : T ⥤ U} {k : S ⥤ U}
    {p : X ⥤ P} {pQ : P ⥤ Q} {pV : X ⥤ V} {e : V ⥤ Q}
    (α : g ⋙ q ⟶ f ⋙ p) (β : h ⋙ qQ ⟶ q ⋙ pQ)
    (γ : k ⋙ qV ⟶ f ⋙ pV) (ρ : (𝟭 U) ⋙ qQ ⟶ qV ⋙ e)
    (u : g ⋙ h ⟶ k) (v : pV ⋙ e ⟶ p ⋙ pQ)
    (hPast :
      (Functor.whiskerRight u qQ ≫
        ((Functor.whiskerLeft k ρ ≫ Functor.whiskerRight γ e) ≫
          Functor.whiskerLeft f v) :
        (g ⋙ h) ⋙ qQ ⟶ f ⋙ (p ⋙ pQ)) =
      ((Functor.whiskerLeft g β ≫ Functor.whiskerRight α pQ) :
        (g ⋙ h) ⋙ qQ ⟶ f ⋙ (p ⋙ pQ))) (A : X) :
    u.app (fR.obj A) ≫ (CategoryTheory.mateEquiv adjF adjQV γ).app A ≫
        (CategoryTheory.mateEquiv adjQV adjQQ ρ).app (pV.obj A) ≫
        qQR.map (v.app A) =
      h.map ((CategoryTheory.mateEquiv adjF adjQ α).app A) ≫
        (CategoryTheory.mateEquiv adjQ adjQQ β).app (p.obj A) := by
  have h1 := Stacks.AlgebraicGeometry.mateEquiv_vpaste adjF adjQV adjQQ γ ρ u v
  have h2 := Stacks.AlgebraicGeometry.mateEquiv_vpaste adjF adjQ adjQQ α β
    (𝟙 (g ⋙ h)) (𝟙 (p ⋙ pQ))
  have hPast' :
      (Functor.whiskerRight u qQ ≫
        ((Functor.whiskerLeft k ρ ≫ Functor.whiskerRight γ e) ≫
          Functor.whiskerLeft f v) :
        (g ⋙ h) ⋙ qQ ⟶ f ⋙ (p ⋙ pQ)) =
      (Functor.whiskerRight (𝟙 (g ⋙ h)) qQ ≫
        ((Functor.whiskerLeft g β ≫ Functor.whiskerRight α pQ) ≫
          Functor.whiskerLeft f (𝟙 (p ⋙ pQ))) :
        (g ⋙ h) ⋙ qQ ⟶ f ⋙ (p ⋙ pQ)) := by
    ext Z
    have hZ := congr_app hPast Z
    simpa using hZ
  have hMate := congrArg (CategoryTheory.mateEquiv adjF adjQQ) hPast'
  rw [h1, h2] at hMate
  have hApp := congr_app hMate A
  simpa using hApp

/-- Geometric coherence for a triple of stack maps: the two ways of reassociating
the selected derived triangle comparisons agree, assuming the corresponding
paste of stack 2-cells agrees. -/
theorem dmPastingTriangleReassociate
    {X S Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom Y X)
    (h : StackInGroupoids.Hom Z Y) (k : StackInGroupoids.Hom Y S)
    (l : StackInGroupoids.Hom Z X) (m : StackInGroupoids.Hom Z S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (g.vcomp f) k)
    (b : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (h.vcomp g) l)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (h.vcomp k) m)
    (d : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (l.vcomp f) m)
    (hPast :
      Pseudofunctor.StrongTrans.associator h g f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) h a ≪≫ c =
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b f ≪≫ d) :
    Functor.isoWhiskerRight
        (dmEtaleDerivedTriangleComparison f g k a hX hS hY)
        (dmStackDerivedPullback h hY hZ) ≪≫
      dmEtaleDerivedTriangleComparison k h m c hY hS hZ =
    Functor.associator (dmStackDerivedPullback f hS hX)
        (dmStackDerivedPullback g hX hY) (dmStackDerivedPullback h hY hZ) ≪≫
      Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
        (dmEtaleDerivedTriangleComparison g h l b hY hX hZ) ≪≫
      dmEtaleDerivedTriangleComparison f l m d hX hS hZ := by
  obtain ⟨-, -, hVert, hWhisk, hAssoc, -, -⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  -- The two-morphism comparison of an identity cell is the identity.
  have hTRefl : ∀ {P Q : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
      (hQ : IsDeligneMumford Q) (p : StackInGroupoids.Hom Q P),
      dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p) = Iso.refl _ := by
    intro P Q hP hQ p
    have h := hVert hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p) (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)
    simp only [Iso.trans_refl] at h
    apply Iso.ext
    have hh := congrArg Iso.hom h
    simp only [Iso.trans_hom] at hh
    rw [Iso.refl_hom]
    calc (dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).hom
        = (dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).hom ≫ 𝟙 _ :=
          (Category.comp_id _).symm
      _ = (dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).hom ≫
            ((dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).hom ≫
              (dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).inv) := by
          rw [(dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).hom_inv_id]
      _ = ((dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).hom ≫
            (dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).hom) ≫
            (dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).inv :=
          (Category.assoc _ _ _).symm
      _ = (dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).hom ≫
            (dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).inv := by
          rw [← hh]
      _ = 𝟙 _ := (dmEtaleDerivedTwoMorphism hP hQ (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Q.toSchPseudofunctor) (G := P.toSchPseudofunctor)) p)).hom_inv_id
  -- Whiskering a stack identity cell is the identity cell.
  have hwR : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) h) k =
      Iso.refl _ := by
    apply Iso.ext
    simp
  have hwL : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
      (h.vcomp g)
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor)) f) =
      Iso.refl _ := by
    apply Iso.ext
    simp
  -- Rearrangements of `≪≫`-equations between isomorphisms.
  have rearrange1 : ∀ {𝒞 : Type (u + 2)} [Category.{u + 2, u + 2} 𝒞]
      {A B C D : 𝒞} {α : A ≅ B} {β : B ≅ C} {γ : A ≅ D} {δ : D ≅ C},
      α ≪≫ β = γ ≪≫ δ → δ ≪≫ β.symm = γ.symm ≪≫ α := by
    intro 𝒞 _ A B C D α β γ δ h
    calc δ ≪≫ β.symm = γ.symm ≪≫ (γ ≪≫ δ) ≪≫ β.symm := by
          simp only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
      _ = γ.symm ≪≫ (α ≪≫ β) ≪≫ β.symm := by rw [← h]
      _ = γ.symm ≪≫ α := by
          simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have rearrange2 : ∀ {𝒞 : Type (u + 2)} [Category.{u + 2, u + 2} 𝒞]
      {A B C : 𝒞} {α : A ≅ B} {β : B ≅ C} {γ : A ≅ C},
      α ≪≫ β = γ → β ≪≫ γ.symm = α.symm := by
    intro 𝒞 _ A B C α β γ h
    calc β ≪≫ γ.symm = (α.symm ≪≫ α) ≪≫ β ≪≫ γ.symm := by
          simp only [Iso.symm_self_id, Iso.refl_trans]
      _ = α.symm ≪≫ (α ≪≫ β) ≪≫ γ.symm := by
          simp only [Iso.trans_assoc]
      _ = α.symm ≪≫ γ ≪≫ γ.symm := by rw [h]
      _ = α.symm := by
          simp only [Iso.self_symm_id, Iso.trans_refl]
  -- Whiskering instance for `a` (identity in the first map).
  have hW1 := hWhisk hS hY hZ a
    (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := Y.toSchPseudofunctor)) h)
  simp only [hwR, hTRefl, Functor.isoWhiskerLeft_refl, Iso.trans_refl] at hW1
  have hW1' := rearrange1 hW1
  have hW1t :
      Functor.isoWhiskerRight (dmEtaleDerivedTwoMorphism hS hY a)
          (dmStackDerivedPullback h hY hZ) ≪≫
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hY hZ k h).symm ≪≫
        dmEtaleDerivedTwoMorphism hS hZ c =
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
          hS hY hZ (g.vcomp f) h).symm ≪≫
        dmEtaleDerivedTwoMorphism hS hZ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) h a) ≪≫
        dmEtaleDerivedTwoMorphism hS hZ c := by
    simp only [← Iso.trans_assoc, hW1']
  -- Whiskering instance for `b` (identity in the second map).
  have hW2 := hWhisk hS hX hZ
    (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor)) f) b
  simp only [hwL, hTRefl, Functor.isoWhiskerRight_refl, Iso.refl_trans] at hW2
  have hW2' := rearrange1 hW2
  have hW2t :
      Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (dmEtaleDerivedTwoMorphism hX hZ b) ≪≫
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
          hS hX hZ f l).symm ≪≫
        dmEtaleDerivedTwoMorphism hS hZ d =
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
          hS hX hZ f (h.vcomp g)).symm ≪≫
        dmEtaleDerivedTwoMorphism hS hZ
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b f) ≪≫
        dmEtaleDerivedTwoMorphism hS hZ d := by
    simp only [← Iso.trans_assoc, hW2']
  -- Associator instance, rearranged to a prefix equality.
  have hAssocInst := hAssoc hS hX hY hZ f g h
  have hAssoc' :
      Functor.associator (dmStackDerivedPullback f hS hX)
          (dmStackDerivedPullback g hX hY) (dmStackDerivedPullback h hY hZ) ≪≫
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
            hS hX hZ f (h.vcomp g) ≪≫
          Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
            (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
              hX hY hZ g h)).symm =
      (dmEtaleDerivedTwoMorphism hS hZ
          (Pseudofunctor.StrongTrans.associator h g f) ≪≫
        dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
          hS hY hZ (g.vcomp f) h ≪≫
        Functor.isoWhiskerRight
          (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
            hS hX hY f g) (dmStackDerivedPullback h hY hZ)).symm :=
    rearrange2 (by simpa only [Iso.trans_assoc] using hAssocInst)
  have hPrefix :
      (Functor.isoWhiskerRight
          (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
            hS hX hY f g) (dmStackDerivedPullback h hY hZ)).symm ≪≫
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
          hS hY hZ (g.vcomp f) h).symm =
      Functor.associator (dmStackDerivedPullback f hS hX)
          (dmStackDerivedPullback g hX hY) (dmStackDerivedPullback h hY hZ) ≪≫
        (Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
            hX hY hZ g h)).symm ≪≫
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
          hS hX hZ f (h.vcomp g)).symm ≪≫
        dmEtaleDerivedTwoMorphism hS hZ
          (Pseudofunctor.StrongTrans.associator h g f) := by
    calc (Functor.isoWhiskerRight
            (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
              hS hX hY f g) (dmStackDerivedPullback h hY hZ)).symm ≪≫
          (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
            hS hY hZ (g.vcomp f) h).symm
        = (dmEtaleDerivedTwoMorphism hS hZ
              (Pseudofunctor.StrongTrans.associator h g f) ≪≫
            dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
              hS hY hZ (g.vcomp f) h ≪≫
            Functor.isoWhiskerRight
              (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
                hS hX hY f g) (dmStackDerivedPullback h hY hZ)).symm ≪≫
            dmEtaleDerivedTwoMorphism hS hZ
              (Pseudofunctor.StrongTrans.associator h g f) := by
          simp only [Iso.trans_symm, Iso.trans_assoc, Iso.symm_self_id,
            Iso.trans_refl]
      _ = Functor.associator (dmStackDerivedPullback f hS hX)
              (dmStackDerivedPullback g hX hY)
              (dmStackDerivedPullback h hY hZ) ≪≫
            (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
                hS hX hZ f (h.vcomp g) ≪≫
              Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
                (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
                  hX hY hZ g h)).symm ≪≫
            dmEtaleDerivedTwoMorphism hS hZ
              (Pseudofunctor.StrongTrans.associator h g f) := by
          rw [← hAssoc']
          simp only [Iso.trans_assoc]
      _ = Functor.associator (dmStackDerivedPullback f hS hX)
              (dmStackDerivedPullback g hX hY)
              (dmStackDerivedPullback h hY hZ) ≪≫
            (Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
              (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
                hX hY hZ g h)).symm ≪≫
            (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
              hS hX hZ f (h.vcomp g)).symm ≪≫
            dmEtaleDerivedTwoMorphism hS hZ
              (Pseudofunctor.StrongTrans.associator h g f) := by
          simp only [Iso.trans_symm, Iso.trans_assoc]
  have hPrefixT :
      (Functor.isoWhiskerRight
          (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
            hS hX hY f g) (dmStackDerivedPullback h hY hZ)).symm ≪≫
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
          hS hY hZ (g.vcomp f) h).symm ≪≫
        dmEtaleDerivedTwoMorphism hS hZ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) h a ≪≫ c) =
      Functor.associator (dmStackDerivedPullback f hS hX)
          (dmStackDerivedPullback g hX hY) (dmStackDerivedPullback h hY hZ) ≪≫
        (Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
            hX hY hZ g h)).symm ≪≫
        (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
          hS hX hZ f (h.vcomp g)).symm ≪≫
        dmEtaleDerivedTwoMorphism hS hZ
          (Pseudofunctor.StrongTrans.associator h g f) ≪≫
        dmEtaleDerivedTwoMorphism hS hZ
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) h a ≪≫ c) := by
    simp only [← Iso.trans_assoc, hPrefix]
  calc Functor.isoWhiskerRight
          (dmEtaleDerivedTriangleComparison f g k a hX hS hY)
          (dmStackDerivedPullback h hY hZ) ≪≫
        dmEtaleDerivedTriangleComparison k h m c hY hS hZ
      = (Functor.isoWhiskerRight
            (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
              hS hX hY f g) (dmStackDerivedPullback h hY hZ)).symm ≪≫
          (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
            hS hY hZ (g.vcomp f) h).symm ≪≫
          dmEtaleDerivedTwoMorphism hS hZ
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) h a ≪≫ c) := by
        rw [dmEtaleDerivedTriangleComparison_eq f g k a hX hS hY,
          dmEtaleDerivedTriangleComparison_eq k h m c hY hS hZ,
          hVert hS hZ
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) h a) c]
        simp only [Functor.isoWhiskerRight_trans,
          ← Functor.isoWhiskerRight_symm, Iso.trans_assoc]
        rw [hW1t]
    _ = Functor.associator (dmStackDerivedPullback f hS hX)
            (dmStackDerivedPullback g hX hY)
            (dmStackDerivedPullback h hY hZ) ≪≫
          (Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
            (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
              hX hY hZ g h)).symm ≪≫
          (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
            hS hX hZ f (h.vcomp g)).symm ≪≫
          dmEtaleDerivedTwoMorphism hS hZ
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b f ≪≫ d) := by
        rw [hPrefixT,
          ← hVert hS hZ (Pseudofunctor.StrongTrans.associator h g f)
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) h a ≪≫ c),
          hPast]
    _ = Functor.associator (dmStackDerivedPullback f hS hX)
            (dmStackDerivedPullback g hX hY)
            (dmStackDerivedPullback h hY hZ) ≪≫
          Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
            (dmEtaleDerivedTriangleComparison g h l b hY hX hZ) ≪≫
          dmEtaleDerivedTriangleComparison f l m d hX hS hZ := by
        rw [dmEtaleDerivedTriangleComparison_eq g h l b hY hX hZ,
          dmEtaleDerivedTriangleComparison_eq f l m d hX hS hZ,
          hVert hS hZ
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b f) d]
        simp only [Functor.isoWhiskerLeft_trans,
          ← Functor.isoWhiskerLeft_symm, Iso.trans_assoc]
        rw [hW2t]

/-- The two pullback-side pastes for the iterated and direct squares agree,
expressed with the chosen derived triangle comparisons. The stacks, maps and
invertible cells are abstract; in the application they are the fibre-product
squares, their commutation cells and the projection cells of the coherence
data, and the direct-pasting hypothesis is its projection-pasting equation. -/
theorem dmPastingPullbackCells
    {X S T U P Q V : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (h : StackInGroupoids.Hom U T) (k : StackInGroupoids.Hom U S)
    (p : StackInGroupoids.Hom P X) (q : StackInGroupoids.Hom P T)
    (pQ : StackInGroupoids.Hom Q P) (qQ : StackInGroupoids.Hom Q U)
    (pV : StackInGroupoids.Hom V X) (qV : StackInGroupoids.Hom V U)
    (e : StackInGroupoids.Hom Q V)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (hV : IsDeligneMumford V)
    (cfg : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := P.toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (p.vcomp f) (q.vcomp g))
    (cqh : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.toSchPseudofunctor) (G := T.toSchPseudofunctor))
      (pQ.vcomp q) (qQ.vcomp h))
    (cfk : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V.toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (pV.vcomp f) (qV.vcomp k))
    (FP : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (e.vcomp pV) (pQ.vcomp p))
    (SP : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.toSchPseudofunctor) (G := U.toSchPseudofunctor))
      (e.vcomp qV) qQ)
    (agh : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := S.toSchPseudofunctor))
      (h.vcomp g) k)
    (hPastDirect :
      Pseudofunctor.StrongTrans.associator e pV f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e cfk ≪≫
          ((Pseudofunctor.StrongTrans.associator e qV k).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) SP k ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qQ agh.symm) =
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) FP f ≪≫
          (Pseudofunctor.StrongTrans.associator pQ p f ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pQ cfg ≪≫
            (Pseudofunctor.StrongTrans.associator pQ q g).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cqh g ≪≫
            Pseudofunctor.StrongTrans.associator qQ h g)) :
    (Functor.whiskerRight
        (dmEtaleDerivedTriangleComparison g h k agh hT hS hU).hom
        (dmStackDerivedPullback qQ hU hQ) ≫
      ((Functor.whiskerLeft (dmStackDerivedPullback k hS hU)
          ((Functor.leftUnitor (dmStackDerivedPullback qQ hU hQ)).hom ≫
            (dmEtaleDerivedTriangleComparison qV e qQ SP hV hU hQ).inv) ≫
        Functor.whiskerRight
          ((dmEtaleDerivedTriangleComparison k qV (qV.vcomp k) (Iso.refl _)
              hU hS hV) ≪≫
            (dmEtaleDerivedTriangleComparison f pV (qV.vcomp k) cfk
              hX hS hV).symm).hom
          (dmStackDerivedPullback e hV hQ)) ≫
        Functor.whiskerLeft (dmStackDerivedPullback f hS hX)
          ((dmEtaleDerivedTriangleComparison pV e (pQ.vcomp p) FP
              hV hX hQ) ≪≫
            (dmEtaleDerivedTriangleComparison p pQ (pQ.vcomp p) (Iso.refl _)
              hP hX hQ).symm).hom)) =
      (Functor.whiskerLeft (dmStackDerivedPullback g hS hT)
          ((dmEtaleDerivedTriangleComparison h qQ (qQ.vcomp h) (Iso.refl _)
              hU hT hQ) ≪≫
            (dmEtaleDerivedTriangleComparison q pQ (qQ.vcomp h) cqh
              hP hT hQ).symm).hom ≫
        Functor.whiskerRight
          ((dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _)
              hT hS hP) ≪≫
            (dmEtaleDerivedTriangleComparison f p (q.vcomp g) cfg
              hX hS hP).symm).hom
          (dmStackDerivedPullback pQ hP hQ)) := by
  classical
  set m0g : StackInGroupoids.Hom Q S := qQ.vcomp (h.vcomp g) with hmdef
  have hwL : ∀ {P' Q' R' : SchPseudofunctor.{u}} (f : P' ⟶ Q') (g : Q' ⟶ R'),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f (Iso.refl g) =
        Iso.refl (f ≫ g) := by
    intro P' Q' R' f g
    apply Iso.ext
    simp only [Bicategory.whiskerLeftIso_hom, Iso.refl_hom, Bicategory.whiskerLeft_id]
  have hwR : ∀ {P' Q' R' : SchPseudofunctor.{u}} (f : P' ⟶ Q') (g : Q' ⟶ R'),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Iso.refl f) g =
        Iso.refl (f ≫ g) := by
    intro P' Q' R' f g
    apply Iso.ext
    simp only [Bicategory.whiskerRightIso_hom, Iso.refl_hom, Bicategory.id_whiskerRight]
  have hwLT : ∀ {P' Q' R' : SchPseudofunctor.{u}} (f : P' ⟶ Q')
      {g h i : Q' ⟶ R'} (α : g ≅ h) (β : h ≅ i),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f (α ≪≫ β) =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f α ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f β := by
    intro P' Q' R' f g h i α β
    apply Iso.ext
    simp only [Bicategory.whiskerLeftIso_hom, Iso.trans_hom, Bicategory.whiskerLeft_comp]
  have hRA := dmPastingTriangleReassociate g h qQ k (qQ.vcomp h) m0g
    hT hS hU hQ agh (Iso.refl _)
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qQ agh.symm)
    (Pseudofunctor.StrongTrans.associator qQ h g)
    (by
      rw [← hwLT qQ agh agh.symm, Iso.self_symm_id, hwL qQ (h.vcomp g),
        hwR (qQ.vcomp h) g]
      have h1 : Pseudofunctor.StrongTrans.associator qQ h g ≪≫
          @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
            (F := Q.toSchPseudofunctor) (G := S.toSchPseudofunctor))
            (qQ.vcomp (h.vcomp g)) =
        Pseudofunctor.StrongTrans.associator qQ h g := Iso.trans_refl _
      have h2 : @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
            (F := Q.toSchPseudofunctor) (G := S.toSchPseudofunctor))
            ((qQ.vcomp h).vcomp g) ≪≫
          Pseudofunctor.StrongTrans.associator qQ h g =
        Pseudofunctor.StrongTrans.associator qQ h g := Iso.refl_trans _
      exact h1.trans h2.symm)
  have hRB := dmPastingTriangleReassociate g q pQ (q.vcomp g) (qQ.vcomp h) m0g
    hT hS hP hQ (Iso.refl _) cqh
    ((Pseudofunctor.StrongTrans.associator pQ q g).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cqh g ≪≫
      Pseudofunctor.StrongTrans.associator qQ h g)
    (Pseudofunctor.StrongTrans.associator qQ h g)
    (by
      simp only [← Iso.trans_assoc]
      rw [hwL pQ (q.vcomp g)]
      exact (congrArg (fun x => ((x ≪≫ (Pseudofunctor.StrongTrans.associator pQ q g).symm) ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cqh g) ≪≫
          Pseudofunctor.StrongTrans.associator qQ h g) (Iso.trans_refl _)).trans
        ((congrArg (fun x => (x ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cqh g) ≪≫
            Pseudofunctor.StrongTrans.associator qQ h g) (Iso.self_symm_id _)).trans
          (congrArg (fun x => x ≪≫ Pseudofunctor.StrongTrans.associator qQ h g)
            (Iso.refl_trans _))))
  have hRC := dmPastingTriangleReassociate f p pQ (q.vcomp g) (pQ.vcomp p) m0g
    hX hS hP hQ cfg (Iso.refl _)
    ((Pseudofunctor.StrongTrans.associator pQ q g).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cqh g ≪≫
      Pseudofunctor.StrongTrans.associator qQ h g)
    (Pseudofunctor.StrongTrans.associator pQ p f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pQ cfg ≪≫
      (Pseudofunctor.StrongTrans.associator pQ q g).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cqh g ≪≫
      Pseudofunctor.StrongTrans.associator qQ h g)
    (by rw [hwR (pQ.vcomp p) f, Iso.refl_trans])
  have hRD := dmPastingTriangleReassociate f pV e (qV.vcomp k) (pQ.vcomp p) m0g
    hX hS hV hQ cfk FP
    ((Pseudofunctor.StrongTrans.associator e qV k).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) SP k ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qQ agh.symm)
    (Pseudofunctor.StrongTrans.associator pQ p f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pQ cfg ≪≫
      (Pseudofunctor.StrongTrans.associator pQ q g).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cqh g ≪≫
      Pseudofunctor.StrongTrans.associator qQ h g)
    hPastDirect
  have hRE := dmPastingTriangleReassociate k qV e (qV.vcomp k) qQ m0g
    hU hS hV hQ (Iso.refl _) SP
    ((Pseudofunctor.StrongTrans.associator e qV k).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) SP k ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qQ agh.symm)
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qQ agh.symm)
    (by
      simp only [← Iso.trans_assoc]
      rw [hwL e (qV.vcomp k)]
      exact (congrArg (fun x => ((x ≪≫ (Pseudofunctor.StrongTrans.associator e qV k).symm) ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) SP k) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qQ agh.symm)
          (Iso.trans_refl _)).trans
        ((congrArg (fun x => (x ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) SP k) ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qQ agh.symm)
          (Iso.self_symm_id _)).trans
          (congrArg (fun x => x ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qQ
            agh.symm) (Iso.refl_trans _))))
  set Niso : dmStackDerivedPullback f hS hX ⋙
        (dmStackDerivedPullback p hX hP ⋙ dmStackDerivedPullback pQ hP hQ) ≅
      dmStackDerivedPullback m0g hS hQ :=
    Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
        (dmEtaleDerivedTriangleComparison p pQ (pQ.vcomp p) (Iso.refl _)
          hP hX hQ) ≪≫
      dmEtaleDerivedTriangleComparison f (pQ.vcomp p) m0g
        (Pseudofunctor.StrongTrans.associator pQ p f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pQ cfg ≪≫
          (Pseudofunctor.StrongTrans.associator pQ q g).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cqh g ≪≫
          Pseudofunctor.StrongTrans.associator qQ h g) hX hS hQ with hNdef
  set lhsIso : (dmStackDerivedPullback g hS hT ⋙ dmStackDerivedPullback h hT hU) ⋙
        dmStackDerivedPullback qQ hU hQ ≅
      dmStackDerivedPullback f hS hX ⋙
        (dmStackDerivedPullback p hX hP ⋙ dmStackDerivedPullback pQ hP hQ) :=
    Functor.isoWhiskerRight
        (dmEtaleDerivedTriangleComparison g h k agh hT hS hU)
        (dmStackDerivedPullback qQ hU hQ) ≪≫
      ((Functor.isoWhiskerLeft (dmStackDerivedPullback k hS hU)
          ((Functor.leftUnitor (dmStackDerivedPullback qQ hU hQ)) ≪≫
            (dmEtaleDerivedTriangleComparison qV e qQ SP hV hU hQ).symm) ≪≫
        Functor.isoWhiskerRight
          ((dmEtaleDerivedTriangleComparison k qV (qV.vcomp k) (Iso.refl _)
              hU hS hV) ≪≫
            (dmEtaleDerivedTriangleComparison f pV (qV.vcomp k) cfk
              hX hS hV).symm)
          (dmStackDerivedPullback e hV hQ)) ≪≫
        Functor.isoWhiskerLeft (dmStackDerivedPullback f hS hX)
          ((dmEtaleDerivedTriangleComparison pV e (pQ.vcomp p) FP
              hV hX hQ) ≪≫
            (dmEtaleDerivedTriangleComparison p pQ (pQ.vcomp p) (Iso.refl _)
              hP hX hQ).symm)) with hlhsdef
  set rhsIso : (dmStackDerivedPullback g hS hT ⋙ dmStackDerivedPullback h hT hU) ⋙
        dmStackDerivedPullback qQ hU hQ ≅
      dmStackDerivedPullback f hS hX ⋙
        (dmStackDerivedPullback p hX hP ⋙ dmStackDerivedPullback pQ hP hQ) :=
    Functor.isoWhiskerLeft (dmStackDerivedPullback g hS hT)
        ((dmEtaleDerivedTriangleComparison h qQ (qQ.vcomp h) (Iso.refl _)
            hU hT hQ) ≪≫
          (dmEtaleDerivedTriangleComparison q pQ (qQ.vcomp h) cqh
            hP hT hQ).symm) ≪≫
      Functor.isoWhiskerRight
        ((dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _)
            hT hS hP) ≪≫
          (dmEtaleDerivedTriangleComparison f p (q.vcomp g) cfg
            hX hS hP).symm)
        (dmStackDerivedPullback pQ hP hQ) with hrhsdef
  have hNorm : lhsIso ≪≫ Niso = rhsIso ≪≫ Niso := by
    apply Iso.ext
    ext A
    have hRAapp := congr_app (congrArg Iso.hom hRA) A
    have hRBapp := congr_app (congrArg Iso.hom hRB) A
    have hRCapp := congr_app (congrArg Iso.hom hRC) A
    have hRDapp := congr_app (congrArg Iso.hom hRD) A
    have hREapp := congr_app (congrArg Iso.hom hRE) A
    simp only [hlhsdef, hrhsdef, hNdef, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.isoWhiskerLeft_trans, ← Functor.isoWhiskerLeft_symm, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
      Functor.isoWhiskerRight_trans, ← Functor.isoWhiskerRight_symm,
      Functor.associator_hom_app, Functor.leftUnitor_hom_app,
      Category.id_comp, Category.assoc]
      at hRAapp hRBapp hRCapp hRDapp hREapp ⊢
    simp only [Iso.inv_hom_id_app_assoc]
    rw [← hRDapp]
    simp only [Iso.inv_hom_id_app_assoc]
    rw [hREapp]
    simp only [Iso.inv_hom_id_app_assoc]
    rw [← hRCapp]
    simp only [Iso.inv_hom_id_app_assoc]
    rw [hRBapp]
    simp only [Iso.inv_hom_id_app_assoc]
    rw [← hRAapp]
    exact congrArg (fun x => (Functor.isoWhiskerRight
        (dmEtaleDerivedTriangleComparison g h k agh hT hS hU)
        (dmStackDerivedPullback qQ hU hQ)).hom.app A ≫ x) (Category.id_comp _)
  have e1 : lhsIso = (lhsIso ≪≫ Niso) ≪≫ Niso.symm := by
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have e2 : (lhsIso ≪≫ Niso) ≪≫ Niso.symm =
      (rhsIso ≪≫ Niso) ≪≫ Niso.symm := by
    rw [hNorm]
  have e3 : (rhsIso ≪≫ Niso) ≪≫ Niso.symm = rhsIso := by
    simp only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  have hIso : lhsIso = rhsIso := e1.trans (e2.trans e3)
  have hHom := congrArg Iso.hom hIso
  simpa only [hlhsdef, hrhsdef, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom] using hHom

/-- With the coherent fibre-product comparison supplied, the derived base-change
pasting identity holds on every derived object. -/
@[blueprint "dm_derived_base_change_pasting_mate_pasting"]
theorem dmDerivedBaseChangePastingMatePasting
    {X S T U : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (g : StackInGroupoids.Hom T S) (h : StackInGroupoids.Hom U T)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (hGeom : Nonempty (TwoFibreProductBaseChangeCoherence.{u, u + 1, u, u + 1}
      (C := Scheme) (F := X.toSchPseudofunctor) (G := S.toSchPseudofunctor)
      (H := T.toSchPseudofunctor) (J := U.toSchPseudofunctor) f g h)) :
    dmDerivedBaseChangePastingTarget f g h hX hS hT hU := by
  classical
  obtain ⟨c⟩ := hGeom
  let P : StackInGroupoids.{u} := twoFibreProductStack f g
  let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  let Q : StackInGroupoids.{u} := twoFibreProductStack q h
  let pQ : StackInGroupoids.Hom Q P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h
  let qQ : StackInGroupoids.Hom Q U := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h
  let k : StackInGroupoids.Hom U S := h.vcomp g
  let V : StackInGroupoids.{u} := twoFibreProductStack f k
  let pV : StackInGroupoids.Hom V X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k
  let qV : StackInGroupoids.Hom V U := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
  intro hP hQ hV
  refine ⟨c, ?_⟩
  intro φ hE pE pVE qVE qQE cg cp cq d A
  -- Uniform square comparison: the derived base change comparison of a
  -- 2-fibre square is the mate of the square isomorphism built from the two
  -- derived triangle comparisons for the common composite `q.vcomp g`.
  have hSquare : ∀ {X S T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
      (g : StackInGroupoids.Hom T S) (hX : IsDeligneMumford X)
      (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
      (hP : IsDeligneMumford (twoFibreProductStack f g)),
      let p : StackInGroupoids.Hom (twoFibreProductStack f g) X :=
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
      let q : StackInGroupoids.Hom (twoFibreProductStack f g) T :=
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
      dmDerivedBaseChangeComparison f g hX hS hT hP =
        mateEquiv
          (derivedPullbackDirectImageAdjunction _ _
            (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
          (derivedPullbackDirectImageAdjunction _ _
            (inducedEtaleRingedToposMorphism q hT hP)).derivedAdj
          ((dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hP) ≪≫
            (dmEtaleDerivedTriangleComparison f p (q.vcomp g)
              (twoFibreProductComm.{u, u + 1} f g) hX hS hP).symm).hom := by
    intro X S T f g hX hS hT hP p q
    -- The two-morphism comparison of an identity cell is the identity.
    have hTRefl : dmEtaleDerivedTwoMorphism hS hP
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack f g).toSchPseudofunctor)
          (G := S.toSchPseudofunctor)) (q.vcomp g)) = Iso.refl _ := by
      obtain ⟨-, -, hVert, -, -, -, -⟩ :=
        dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
      let e := dmEtaleDerivedTwoMorphism hS hP
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack f g).toSchPseudofunctor)
          (G := S.toSchPseudofunctor)) (q.vcomp g))
      have hh := hVert hS hP
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack f g).toSchPseudofunctor)
          (G := S.toSchPseudofunctor)) (q.vcomp g))
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack f g).toSchPseudofunctor)
          (G := S.toSchPseudofunctor)) (q.vcomp g))
      simp only [Iso.trans_refl] at hh
      have h : e = e ≪≫ e := hh
      calc e = Iso.refl _ ≪≫ e := (Iso.refl_trans e).symm
        _ = (e.symm ≪≫ e) ≪≫ e := by rw [e.symm_self_id]
        _ = e.symm ≪≫ (e ≪≫ e) := by rw [Iso.trans_assoc]
        _ = e.symm ≪≫ e := (congrArg (fun x => e.symm ≪≫ x) h).symm
        _ = Iso.refl _ := e.symm_self_id
    have hIso : (dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _)
          hT hS hP) ≪≫
        (dmEtaleDerivedTriangleComparison f p (q.vcomp g)
          (twoFibreProductComm.{u, u + 1} f g) hX hS hP).symm =
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP g q).symm ≪≫
        (dmEtaleDerivedTwoMorphism hS hP (twoFibreProductComm.{u, u + 1} f g)).symm ≪≫
        dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p := by
      rw [dmEtaleDerivedTriangleComparison_eq g q (q.vcomp g) (Iso.refl _) hT hS hP,
        dmEtaleDerivedTriangleComparison_eq f p (q.vcomp g)
          (twoFibreProductComm.{u, u + 1} f g) hX hS hP,
        hTRefl]
      simp only [Iso.trans_symm, Iso.trans_refl]
      rfl
    exact (dmDerivedBaseChangeComparisonOfCell_eq f g p q
      (twoFibreProductComm.{u, u + 1} f g) hX hS hP hT
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hT hP g q)
      (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hS hX hP f p)).trans
      (congrArg (mateEquiv
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism q hT hP)).derivedAdj)
        (congrArg Iso.hom hIso.symm))
  -- The direct pasting of the fibre-product squares is the projection
  -- pasting of the coherence data, the extra final whisker being an identity.
  have hPastDirect :
      Pseudofunctor.StrongTrans.associator c.equivalence.hom pV f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) c.equivalence.hom
            (twoFibreProductComm.{u, u + 1} f k) ≪≫
          ((Pseudofunctor.StrongTrans.associator c.equivalence.hom qV k).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              c.secondProjection k ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) qQ
              (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
                (F := U.toSchPseudofunctor) (G := S.toSchPseudofunctor)) k).symm) =
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            c.firstProjection f ≪≫
          (Pseudofunctor.StrongTrans.associator pQ p f ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) pQ
              (twoFibreProductComm.{u, u + 1} f g) ≪≫
            (Pseudofunctor.StrongTrans.associator pQ q g).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (twoFibreProductComm.{u, u + 1} q h) g ≪≫
            Pseudofunctor.StrongTrans.associator qQ h g) := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Iso.refl_inv,
      Bicategory.whiskerLeft_id]
    rw [Category.comp_id]
    exact c.projectionPasting
  have hPull := dmPastingPullbackCells f g h k p q pQ qQ pV qV c.equivalence.hom
    hX hS hT hU hP hQ hV
    (twoFibreProductComm.{u, u + 1} f g) (twoFibreProductComm.{u, u + 1} q h)
    (twoFibreProductComm.{u, u + 1} f k) c.firstProjection c.secondProjection
    (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := S.toSchPseudofunctor)) k) hPastDirect
  let adjF := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX)).derivedAdj
  let adjQ := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism q hT hP)).derivedAdj
  let adjQV := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism qV hU hV)).derivedAdj
  let adjQQ := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism qQ hU hQ)).derivedAdj
  let α := ((dmEtaleDerivedTriangleComparison g q (q.vcomp g) (Iso.refl _) hT hS hP) ≪≫
    (dmEtaleDerivedTriangleComparison f p (q.vcomp g)
      (twoFibreProductComm.{u, u + 1} f g) hX hS hP).symm).hom
  let β := ((dmEtaleDerivedTriangleComparison h qQ (qQ.vcomp h) (Iso.refl _) hU hT hQ) ≪≫
    (dmEtaleDerivedTriangleComparison q pQ (qQ.vcomp h)
      (twoFibreProductComm.{u, u + 1} q h) hP hT hQ).symm).hom
  let γ := ((dmEtaleDerivedTriangleComparison k qV (qV.vcomp k) (Iso.refl _) hU hS hV) ≪≫
    (dmEtaleDerivedTriangleComparison f pV (qV.vcomp k)
      (twoFibreProductComm.{u, u + 1} f k) hX hS hV).symm).hom
  let ρ := ((Functor.leftUnitor (dmStackDerivedPullback qQ hU hQ)).hom ≫
    (dmEtaleDerivedTriangleComparison qV c.equivalence.hom qQ
      c.secondProjection hV hU hQ).inv)
  let u := ((dmEtaleDerivedTriangleComparison g h k
    (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := S.toSchPseudofunctor)) k) hT hS hU).hom)
  let v := ((dmEtaleDerivedTriangleComparison pV c.equivalence.hom (pQ.vcomp p)
      c.firstProjection hV hX hQ) ≪≫
    (dmEtaleDerivedTriangleComparison p pQ (pQ.vcomp p) (Iso.refl _)
      hP hX hQ).symm).hom
  have hKey := dmPastingMatesOfPullbackCells adjF adjQ adjQV adjQQ α β γ ρ u v hPull A
  have hMateFk : mateEquiv adjF adjQV γ =
      dmDerivedBaseChangeComparison f k hX hS hU hV := (hSquare f k hX hS hU hV).symm
  have hMateFg : mateEquiv adjF adjQ α =
      dmDerivedBaseChangeComparison f g hX hS hT hP := (hSquare f g hX hS hT hP).symm
  have hMateQh : mateEquiv adjQ adjQQ β =
      dmDerivedBaseChangeComparison q h hP hT hU hQ := (hSquare q h hP hT hU hQ).symm
  rw [hMateFk, hMateFg, hMateQh] at hKey
  exact hKey

end HodgeAtoms.Stack
