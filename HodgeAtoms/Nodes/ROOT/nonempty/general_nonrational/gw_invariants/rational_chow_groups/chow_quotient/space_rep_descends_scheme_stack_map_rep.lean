module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stacks_04S6_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.space_rep_from_iso_classes
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.iso_class_presheaf_two_fibre_product_isSheaf_of_thin
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma eqToHom_comp_iso_hom {α : Type*} {C : Type*} [Category C]
    (F G : α → C) (e : ∀ a, F a ≅ G a) {a b : α} (h : a = b) :
    eqToHom (congrArg F h) ≫ (e b).hom = (e a).hom ≫ eqToHom (congrArg G h) := by
  cases h; simp

private lemma map_eqToHom_comp_eq {α : Type*} {D C : Type*} [Category D] [Category C]
    (F : D ⥤ C) (g : α → D) (H : α → C) (heq : ∀ a, F.obj (g a) = H a)
    {a b : α} (h : a = b) :
    F.map (eqToHom (congrArg g h)) ≫ eqToHom (heq b) =
      eqToHom (heq a) ≫ eqToHom (congrArg H h) := by
  cases h; simp

private lemma yonedaEquiv_inverse_obj (T S : Scheme.{u}) (Z : StackInGroupoids.{u})
    (y : Z.toSchPseudofunctor.obj ⟨op T⟩) (g : S ⟶ T) :
    (((StackInGroupoids.yonedaEquiv T Z).inverse.obj y).app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) =
      (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y := by
  have hObjFun := congrArg (fun e => e.obj y)
    (StackInGroupoids.yonedaEquiv_inverse T Z)
  have hObj : (StackInGroupoids.yonedaEquiv T Z).inverse.obj y =
      CategoryTheory.Pseudofunctor.yonedaPullbackObj Z.toSchPseudofunctor T y := by
    simpa only [CategoryTheory.Pseudofunctor.yonedaPullback] using hObjFun
  rw [hObj]
  change ((CategoryTheory.Pseudofunctor.yonedaPullbackObj Z.toSchPseudofunctor T y).app
      ⟨op S⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) =
    (Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y
  rw [CategoryTheory.Pseudofunctor.yonedaPullbackObj_app]
  simp [CategoryTheory.Pseudofunctor.yonedaPullbackApp]

/-- In a stack in groupoids with thin fibres, isomorphism of objects descends along any single
flat, locally finitely presented, surjective morphism of schemes. -/
private lemma nonempty_iso_of_fppf_singleton_of_thin
    (Q : StackInGroupoids.{u})
    (hThin : ∀ b : Scheme.{u}ᵒᵖ, ∀ (c d : Q.toSchPseudofunctor.obj ⟨b⟩), Subsingleton (c ⟶ d))
    {W T : Scheme.{u}} (π : W ⟶ T)
    [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    {c d : Q.toSchPseudofunctor.obj ⟨op T⟩}
    (hiso : Nonempty ((Q.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj c ≅
      (Q.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj d)) :
    Nonempty (c ≅ d) := by
  classical
  obtain ⟨e⟩ := hiso
  have hpre : Q.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := Q.isStack.toIsPrestack
  have hcov : Sieve.generate (Presieve.singleton π) ∈ Scheme.fppfTopology T :=
    generate_singleton_mem_fppf π
  let s : ∀ ⦃Y : Scheme.{u}⦄ (g : Y ⟶ T) (gf₁ : Y ⟶ T) (gf₂ : Y ⟶ T),
      g ≫ 𝟙 T = gf₁ → g ≫ 𝟙 T = gf₂ →
      Sieve.generate (Presieve.singleton π) g →
      ((Q.toSchPseudofunctor.map gf₁.op.toLoc).toFunctor.obj c ⟶
        (Q.toSchPseudofunctor.map gf₂.op.toLoc).toFunctor.obj d) := by
    intro Y g gf₁ gf₂ hgf₁ hgf₂ hg
    have hu_ex : ∃ u : Y ⟶ W, u ≫ π = g := by
      obtain ⟨Z, u, g₀, hg₀, hcomp⟩ := hg
      cases hg₀
      exact ⟨u, hcomp⟩
    exact Pseudofunctor.LocallyDiscreteOpToCat.pullHom e.hom hu_ex.choose gf₁ gf₂
      (by rw [hu_ex.choose_spec, ← hgf₁, Category.comp_id])
      (by rw [hu_ex.choose_spec, ← hgf₂, Category.comp_id])
  let φ_id : (Q.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj c ⟶
      (Q.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj d :=
    Pseudofunctor.IsPrestack.glue (F := Q.toSchPseudofunctor) (J := Scheme.fppfTopology)
      (f₁ := 𝟙 T) (f₂ := 𝟙 T) hcov s (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        (hThin _ _ _).allEq _ _)
  let φ : c ⟶ d :=
    (Q.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app c ≫ φ_id ≫
      (Q.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app d
  have : IsIso φ := (Q.isGroupoid T).all_isIso φ
  exact ⟨asIso φ⟩

/-- Pulling back a smooth atlas along a test map `schemeStack T ⟶ S` yields a representation
whose étale presentation is both smooth and surjective over `T`. -/
private lemma exists_smooth_surj_etale_presentation
    {S : StackInGroupoids.{u}} (aS : SmoothAtlas S.toSchPseudofunctor)
    {T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack T) S) :
    ∃ (RT : SpaceRep aS.map a) (π : EtalePresentation RT.space),
      Smooth (yoneda.preimage (π.a ≫ RT.toBase)) ∧
      Surjective (yoneda.preimage (π.a ≫ RT.toBase)) := by
  classical
  obtain ⟨RT, π_sm, hSm⟩ := aS.isSmooth.2.2 T a
  obtain ⟨RT', π_surj, hSurj⟩ := aS.isSurjective.2.2 T a
  -- Compare `RT.space` and `RT'.space` over `T`.
  let toRT : RT'.space ⟶ RT.space :=
    { app := fun b => TypeCat.ofHom fun x => RT.pointOf (RT'.objOf x)
      naturality := fun b b' v => by
        ext x
        change RT.pointOf (RT'.objOf (RT'.space.map v x)) =
          RT.space.map v (RT.pointOf (RT'.objOf x))
        rw [← RT.pointOf_restrict v (RT'.objOf x), RT.pointOf_eq_iff]
        exact ⟨((RT'.naturality v).app (show ULift.{u + 1} (Discrete (RT'.space.obj b)) from ⟨⟨x⟩⟩))⟩ }
  have htoRT_base : toRT ≫ RT.toBase = RT'.toBase := by
    ext b x
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
      (RT.objOf (RT.pointOf (RT'.objOf x))).snd =
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b (RT'.objOf x).snd
    have := RT.isEquivalence b
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
      ((RT.equiv b).asEquivalence.counitIso.app (RT'.objOf x)).hom.snd
  let e_sm : π_sm.U ⟶ T := yoneda.preimage (π_sm.a ≫ RT.toBase)
  let e_surj : π_surj.U ⟶ T := yoneda.preimage (π_surj.a ≫ RT'.toBase)
  have hSurj_sm : Surjective e_sm := by
    let P := π_sm.isEtaleAtlas.relativelyRepresentable.pullback (π_surj.a ≫ toRT)
    let p₁ : P ⟶ π_sm.U := π_sm.isEtaleAtlas.relativelyRepresentable.fst' (π_surj.a ≫ toRT)
    let p₂ : P ⟶ π_surj.U := π_sm.isEtaleAtlas.relativelyRepresentable.snd (π_surj.a ≫ toRT)
    have hp₂_surj : Surjective p₂ := π_sm.isEtaleAtlas.surjective_snd (π_surj.a ≫ toRT)
    have hpb : yoneda.map p₁ ≫ π_sm.a = yoneda.map p₂ ≫ π_surj.a ≫ toRT :=
      (π_sm.isEtaleAtlas.relativelyRepresentable.isPullback' (π_surj.a ≫ toRT)).w
    have hcomp : p₁ ≫ e_sm = p₂ ≫ e_surj := yoneda.map_injective (by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        show yoneda.map e_sm = π_sm.a ≫ RT.toBase from yoneda.map_preimage _,
        show yoneda.map e_surj = π_surj.a ≫ RT'.toBase from yoneda.map_preimage _,
        ← Category.assoc, hpb, Category.assoc, Category.assoc, htoRT_base])
    have : Surjective p₂ := hp₂_surj
    have : Surjective e_surj := hSurj
    have : Surjective (p₂ ≫ e_surj) := inferInstance
    rw [← hcomp] at this
    exact Surjective.of_comp p₁ e_sm
  exact ⟨RT, π_sm, hSm, hSurj_sm⟩

/-- Pulling back a sheaf along a morphism of sheaves in `SchemePresheaf` stays an fppf sheaf. -/
private lemma isSheaf_pullback {A B C : SchemePresheaf.{u}} (f : A ⟶ C) (g : B ⟶ C)
    (hA : Presieve.IsSheaf Scheme.fppfTopology A)
    (hB : Presieve.IsSheaf Scheme.fppfTopology B)
    (hC : Presieve.IsSheaf Scheme.fppfTopology C) :
    Presieve.IsSheaf Scheme.fppfTopology (pullback f g) := by
  let A_sh : Sheaf Scheme.fppfTopology (Type u) :=
    ⟨A, (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology A).2 hA⟩
  let B_sh : Sheaf Scheme.fppfTopology (Type u) :=
    ⟨B, (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology B).2 hB⟩
  let C_sh : Sheaf Scheme.fppfTopology (Type u) :=
    ⟨C, (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology C).2 hC⟩
  let D : WalkingCospan ⥤ Sheaf Scheme.fppfTopology (Type u) :=
    cospan (⟨f⟩ : A_sh ⟶ C_sh) (⟨g⟩ : B_sh ⟶ C_sh)
  let eD : cospan f g ≅ D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
    cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
  exact (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology (pullback f g)).1
    (Sheaf.isSheaf_of_isLimit D
      ((Cone.postcompose eD.hom).obj (limit.cone (cospan f g)))
      ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _)))

private def CoverData (T : Scheme.{u}) : Type u :=
  ∀ _ : T, Σ (V : T.affineOpens) (n : ℕ), Ideal (MvPolynomial (Fin n) Γ((V.val : Scheme.{u}), ⊤))

private noncomputable def coverPiece {T : Scheme.{u}} (fam : CoverData T) (t : T) : Scheme.{u} :=
  Spec (CommRingCat.of (MvPolynomial (Fin (fam t).2.1) Γ(((fam t).1.val : Scheme.{u}), ⊤) ⧸ (fam t).2.2))

private noncomputable def coverPieceMap {T : Scheme.{u}} (fam : CoverData T) (t : T) :
    coverPiece fam t ⟶ T :=
  haveI : IsAffine ((fam t).1.val : Scheme.{u}) := (fam t).1.2
  Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (fam t).2.2).comp MvPolynomial.C)) ≫
    ((fam t).1.val : Scheme.{u}).isoSpec.inv ≫ (fam t).1.val.ι

private noncomputable def coverScheme {T : Scheme.{u}} (fam : CoverData T) : Scheme.{u} :=
  ∐ coverPiece fam

private noncomputable def coverMap {T : Scheme.{u}} (fam : CoverData T) : coverScheme fam ⟶ T :=
  Limits.Sigma.desc (coverPieceMap fam)

private def GoodCover (T : Scheme.{u}) : Type u :=
  { fam : CoverData T //
    Flat (coverMap fam) ∧ LocallyOfFinitePresentation (coverMap fam) ∧ Surjective (coverMap fam) }

/-- Every smooth surjective morphism `e : E ⟶ T` is refined by a scheme `coverScheme fam` from
the `u`-small family `GoodCover T`, admitting a morphism `h : coverScheme fam ⟶ E` over `T`. -/
private lemma exists_goodCover_factor {E T : Scheme.{u}} (e : E ⟶ T)
    [Smooth e] [Surjective e] :
    ∃ (fc : GoodCover T) (h : coverScheme fc.1 ⟶ E), h ≫ e = coverMap fc.1 := by
  classical
  have hpiece : ∀ t : T, ∃ (V : T.affineOpens) (n : ℕ)
      (I : Ideal (MvPolynomial (Fin n) Γ((V.val : Scheme.{u}), ⊤)))
      (W : E.affineOpens)
      (iso : Spec (CommRingCat.of (MvPolynomial (Fin n) Γ((V.val : Scheme.{u}), ⊤) ⧸ I)) ≅ W.val),
      t ∈ V.val ∧
      (∃ x : W.val, (W.val.ι ≫ e) x = t) ∧
      (haveI : IsAffine (V.val : Scheme.{u}) := V.2
       iso.hom ≫ W.val.ι ≫ e =
        Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp MvPolynomial.C)) ≫
          (V.val : Scheme.{u}).isoSpec.inv ≫ V.val.ι) := by
    intro t
    obtain ⟨x₀, hx₀⟩ := e.surjective t
    obtain ⟨V, hVaff, htV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := T) (x := t) (U := ⊤) trivial
    let V' : T.affineOpens := ⟨V, hVaff⟩
    have hx₀_pre : x₀ ∈ e ⁻¹ᵁ V := by
      change e x₀ ∈ V; rw [hx₀]; exact htV
    obtain ⟨W, hWaff, hx₀W, hWsub⟩ :=
      exists_isAffineOpen_mem_and_subset (X := E) (x := x₀) (U := e ⁻¹ᵁ V) hx₀_pre
    let W' : E.affineOpens := ⟨W, hWaff⟩
    have : IsAffine (V : Scheme.{u}) := hVaff
    have : IsAffine (W : Scheme.{u}) := hWaff
    let fWV : (W : Scheme.{u}) ⟶ (V : Scheme.{u}) := e.resLE V W hWsub
    have hfWV_comp : fWV ≫ V.ι = W.ι ≫ e := Scheme.Hom.resLE_comp_ι e hWsub
    have : LocallyOfFiniteType (fWV ≫ V.ι) := by rw [hfWV_comp]; infer_instance
    have : LocallyOfFiniteType fWV := locallyOfFiniteType_of_comp fWV V.ι
    let φ : Γ((V : Scheme.{u}), ⊤) ⟶ Γ((W : Scheme.{u}), ⊤) := fWV.appTop
    have hφ_ring : φ.hom.FiniteType := by
      have hspec : LocallyOfFiniteType (Spec.map φ) := by
        have hfac : Spec.map φ = (W : Scheme.{u}).isoSpec.inv ≫ fWV ≫ (V : Scheme.{u}).isoSpec.hom := by
          rw [← Scheme.isoSpec_hom_naturality fWV, Iso.inv_hom_id_assoc]
        rw [hfac]; infer_instance
      exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 hspec
    let _ : Algebra Γ((V : Scheme.{u}), ⊤) Γ((W : Scheme.{u}), ⊤) := φ.hom.toAlgebra
    have hFT : Algebra.FiniteType Γ((V : Scheme.{u}), ⊤) Γ((W : Scheme.{u}), ⊤) := hφ_ring
    obtain ⟨n, algF, hsurj⟩ :=
      (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := Γ((V : Scheme.{u}), ⊤))
        (S := Γ((W : Scheme.{u}), ⊤))).1 hFT
    let I : Ideal (MvPolynomial (Fin n) Γ((V : Scheme.{u}), ⊤)) := RingHom.ker algF.toRingHom
    let eAlg : (MvPolynomial (Fin n) Γ((V : Scheme.{u}), ⊤) ⧸ I) ≃ₐ[Γ((V : Scheme.{u}), ⊤)]
        Γ((W : Scheme.{u}), ⊤) := Ideal.quotientKerAlgEquivOfSurjective hsurj
    let eRing : CommRingCat.of (MvPolynomial (Fin n) Γ((V : Scheme.{u}), ⊤) ⧸ I) ≅
        Γ((W : Scheme.{u}), ⊤) := eAlg.toRingEquiv.toCommRingCatIso
    have heRing_comm : CommRingCat.ofHom ((Ideal.Quotient.mk I).comp MvPolynomial.C) ≫ eRing.hom = φ := by
      ext r
      exact eAlg.commutes r
    let iso : Spec (CommRingCat.of (MvPolynomial (Fin n) Γ((V : Scheme.{u}), ⊤) ⧸ I)) ≅ W :=
      Scheme.Spec.mapIso eRing.symm.op ≪≫ (W : Scheme.{u}).isoSpec.symm
    have hiso_comm : iso.hom ≫ W.ι ≫ e =
        Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp MvPolynomial.C)) ≫
          (V : Scheme.{u}).isoSpec.inv ≫ V.ι := by
      rw [← hfWV_comp]
      dsimp only [iso, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc]
      have h1 : (W : Scheme.{u}).isoSpec.inv ≫ fWV = Spec.map φ ≫ (V : Scheme.{u}).isoSpec.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact (Scheme.isoSpec_hom_naturality fWV).symm
      rw [← Category.assoc (W : Scheme.{u}).isoSpec.inv fWV V.ι, h1, Category.assoc]
      have h2 : (Scheme.Spec.mapIso eRing.symm.op).hom ≫ Spec.map φ =
          Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp MvPolynomial.C)) := by
        change Spec.map eRing.inv ≫ Spec.map φ = _
        rw [← Spec.map_comp]
        congr 1
        exact (Iso.comp_inv_eq eRing).2 heRing_comm.symm
      rw [← Category.assoc (Scheme.Spec.mapIso eRing.symm.op).hom (Spec.map φ), h2]
    exact ⟨V', n, I, W', iso, htV, ⟨⟨x₀, hx₀W⟩, hx₀⟩, hiso_comm⟩
  choose V n I W iso htV hpt hiso using hpiece
  let fam : CoverData T := fun t => ⟨V t, n t, I t⟩
  let h : coverScheme fam ⟶ E := Limits.Sigma.desc fun t => (iso t).hom ≫ (W t).val.ι
  have hh_comp : h ≫ e = coverMap fam := by
    apply Limits.Sigma.hom_ext
    intro t
    dsimp only [h, coverMap]
    erw [← Category.assoc, Limits.Sigma.ι_comp_desc, Category.assoc, hiso t, Limits.Sigma.ι_comp_desc]
    rfl
  have hcov_sm : Smooth (coverMap fam) := by
    have : IsZariskiLocalAtSource @Smooth.{u} :=
      AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u})
    have hsm_piece : ∀ t : T, Smooth (coverPieceMap fam t) := fun t => by
      have h1 : coverPieceMap fam t = (iso t).hom ≫ (W t).val.ι ≫ e := (hiso t).symm
      have hsm1 : Smooth (iso t).hom := inferInstance
      have hsm2 : Smooth ((W t).val.ι ≫ e) := inferInstance
      rw [h1]
      exact MorphismProperty.comp_mem @Smooth.{u} (iso t).hom ((W t).val.ι ≫ e) hsm1 hsm2
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) hsm_piece
  have hcov_surj : Surjective (coverMap fam) := by
    refine ⟨fun t => ?_⟩
    obtain ⟨w, hw⟩ := hpt t
    refine ⟨Sigma.ι (coverPiece fam) t ((iso t).inv w), ?_⟩
    have h1 : Sigma.ι (coverPiece fam) t ≫ coverMap fam = coverPieceMap fam t :=
      Limits.Sigma.ι_comp_desc (coverPieceMap fam) t
    have h2 : (coverMap fam) ((Sigma.ι (coverPiece fam) t) ((iso t).inv w)) =
        (coverPieceMap fam t) ((iso t).inv w) := by
      change (Sigma.ι (coverPiece fam) t ≫ coverMap fam) ((iso t).inv w) = _
      rw [h1]
    rw [h2]
    have h3 : coverPieceMap fam t = (iso t).hom ≫ (W t).val.ι ≫ e := (hiso t).symm
    rw [h3]
    change ((W t).val.ι ≫ e) ((iso t).hom ((iso t).inv w)) = t
    have h4 : (iso t).hom ((iso t).inv w) = w := by
      change ((iso t).inv ≫ (iso t).hom) w = w
      rw [(iso t).inv_hom_id]
      rfl
    rw [h4, hw]
  have : Smooth (coverMap fam) := hcov_sm
  exact ⟨⟨fam, inferInstance, inferInstance, hcov_surj⟩, h, hh_comp⟩

public section

/-- An arbitrary scheme test of a map of algebraic stacks is represented by an
algebraic space when all fibres of the test have at most one arrow between
each pair of objects. The smooth atlas gives a presentation via Stacks 04S6. -/
@[blueprint "HodgeAtoms.Stack.spaceRep_of_thin_algebraic"]
theorem spaceRep_of_thin_algebraic
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (hS : IsAlgebraicStack S) (hX : IsAlgebraicStack X)
    {B : Scheme.{u}} (r : StackInGroupoids.Hom (schemeStack B) X)
    (hThin : ∀ b : Scheme.{u}ᵒᵖ, ∀ c d :
      CategoricalPullback (p.app ⟨b⟩).toFunctor (r.app ⟨b⟩).toFunctor, Subsingleton (c ⟶ d)) :
    Nonempty (SpaceRep p r) := by
  classical
  let D : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (p.app ⟨b⟩).toFunctor (r.app ⟨b⟩).toFunctor
  let M : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → (D b ⥤ D b') :=
    fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p r v
  let mId : ∀ b, M (𝟙 b) ≅ 𝟭 (D b) := fun b => twoFibreProductMapId.{u, u + 1} p r b
  let mComp : ∀ {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      M (v ≫ w) ≅ M v ⋙ M w := fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} p r v w (v ≫ w) rfl
  have hGroupoid : ∀ b : Scheme.{u}ᵒᵖ, IsGroupoid (D b) := fun b =>
    twoFibreProduct_isGroupoid.{u, u + 1} p r S.isGroupoid (schemeStack B).isGroupoid b.unop
  -- Fix a smooth atlas `aS` of `S` and `RW : SpaceRep (aS.map.vcomp p) r`.
  obtain ⟨aS⟩ := hS.nonempty_smoothAtlas
  obtain ⟨RW, _⟩ := (hX.diagonal aS.U (aS.map.vcomp p)).2.2 B r
  let toGlob {b : Scheme.{u}ᵒᵖ}
      (z : CategoricalPullback ((aS.map.vcomp p).app ⟨b⟩).toFunctor (r.app ⟨b⟩).toFunctor) : D b :=
    ⟨(aS.map.app ⟨b⟩).toFunctor.obj z.fst, z.snd, z.iso⟩
  have htoGlob_map : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (z : CategoricalPullback ((aS.map.vcomp p).app ⟨b⟩).toFunctor (r.app ⟨b⟩).toFunctor),
      Nonempty (toGlob ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (aS.map.vcomp p) r v).obj z) ≅
        (M v).obj (toGlob z)) := by
    intro b b' v z
    refine ⟨CategoricalPullback.mkIso ((Cat.Hom.toNatIso (aS.map.naturality v.toLoc)).app z.fst)
      (Iso.refl _) ?_⟩
    erw [(r.app ⟨b'⟩).toFunctor.map_id _, Category.comp_id]
    have hcomp : ((aS.map.vcomp p).naturality v.toLoc).hom.toNatTrans.app z.fst =
        (p.app ⟨b'⟩).toFunctor.map ((aS.map.naturality v.toLoc).hom.toNatTrans.app z.fst) ≫
          (p.naturality v.toLoc).hom.toNatTrans.app ((aS.map.app ⟨b⟩).toFunctor.obj z.fst) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app aS.map p v.toLoc z.fst
    change (p.app ⟨b'⟩).toFunctor.map ((aS.map.naturality v.toLoc).hom.toNatTrans.app z.fst) ≫
        (p.naturality v.toLoc).hom.toNatTrans.app ((aS.map.app ⟨b⟩).toFunctor.obj z.fst) ≫
        (X.toSchPseudofunctor.map v.toLoc).toFunctor.map z.iso.hom ≫
        (r.naturality v.toLoc).inv.toNatTrans.app z.snd =
      ((aS.map.vcomp p).naturality v.toLoc).hom.toNatTrans.app z.fst ≫
        (X.toSchPseudofunctor.map v.toLoc).toFunctor.map z.iso.hom ≫
        (r.naturality v.toLoc).inv.toNatTrans.app z.snd
    rw [hcomp]; erw [Category.assoc]; rfl
  -- Helper: given `c : D (op T)` and a representation `RT : SpaceRep aS.map a_c`, build `ψ_RW : RT.space ⟶ RW.space`.
  let mkObjW {T : Scheme.{u}} (c : D (op T))
      (RT : SpaceRep aS.map ((StackInGroupoids.yonedaEquiv T S).inverse.obj c.fst))
      (W : Scheme.{u}) (z : RT.space.obj (op W)) :
      CategoricalPullback ((aS.map.vcomp p).app ⟨op W⟩).toFunctor (r.app ⟨op W⟩).toFunctor :=
    let oz := RT.objOf z
    let t : W ⟶ T := oz.snd.down.as
    let c_t : D (op W) := (M t.op).obj c
    have h_ac : (((StackInGroupoids.yonedaEquiv T S).inverse.obj c.fst).app ⟨op W⟩).toFunctor.obj oz.snd =
        c_t.fst := yonedaEquiv_inverse_obj T W S c.fst t
    let iso_S : (aS.map.app ⟨op W⟩).toFunctor.obj oz.fst ≅ c_t.fst := oz.iso ≪≫ eqToIso h_ac
    ⟨oz.fst, c_t.snd, (p.app ⟨op W⟩).toFunctor.mapIso iso_S ≪≫ c_t.iso⟩
  have hmkObjW_glob : ∀ {T : Scheme.{u}} (c : D (op T))
      (RT : SpaceRep aS.map ((StackInGroupoids.yonedaEquiv T S).inverse.obj c.fst))
      (W : Scheme.{u}) (z : RT.space.obj (op W)),
      Nonempty (toGlob (mkObjW c RT W z) ≅ (M (RT.toBase.app (op W) z).op).obj c) := by
    intro T c RT W z
    let oz := RT.objOf z
    let t : W ⟶ T := oz.snd.down.as
    let c_t : D (op W) := (M t.op).obj c
    have h_ac : (((StackInGroupoids.yonedaEquiv T S).inverse.obj c.fst).app ⟨op W⟩).toFunctor.obj oz.snd =
        c_t.fst := yonedaEquiv_inverse_obj T W S c.fst t
    let iso_S : (aS.map.app ⟨op W⟩).toFunctor.obj oz.fst ≅ c_t.fst := oz.iso ≪≫ eqToIso h_ac
    refine ⟨CategoricalPullback.mkIso iso_S (Iso.refl _) ?_⟩
    change (p.app ⟨op W⟩).toFunctor.map iso_S.hom ≫ c_t.iso.hom =
      ((p.app ⟨op W⟩).toFunctor.map iso_S.hom ≫ c_t.iso.hom) ≫ (r.app ⟨op W⟩).toFunctor.map (𝟙 c_t.snd)
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hLift : ∀ {T : Scheme.{u}} (c : D (op T))
      (RT : SpaceRep aS.map ((StackInGroupoids.yonedaEquiv T S).inverse.obj c.fst)),
      ∃ ψ : RT.space ⟶ RW.space,
        (∀ (W : Scheme.{u}) (z : RT.space.obj (op W)), ψ.app (op W) z = RW.pointOf (mkObjW c RT W z)) ∧
        (∀ (W : Scheme.{u}) (z : RT.space.obj (op W)),
          Nonempty (toGlob (RW.objOf (ψ.app (op W) z)) ≅
            (M (RT.toBase.app (op W) z).op).obj c)) := by
    intro T c RT
    let a_c : StackInGroupoids.Hom (schemeStack T) S :=
      (StackInGroupoids.yonedaEquiv T S).inverse.obj c.fst
    let ψ : RT.space ⟶ RW.space :=
      { app := fun W => TypeCat.ofHom fun z => RW.pointOf (mkObjW c RT W.unop z)
        naturality := fun W₁ W₂ v => by
          ext z
          change RW.pointOf (mkObjW c RT W₂.unop (RT.space.map v z)) =
            RW.space.map v (RW.pointOf (mkObjW c RT W₁.unop z))
          rw [← RW.pointOf_restrict v (mkObjW c RT W₁.unop z), RW.pointOf_eq_iff]
          let eRT : RT.objOf (RT.space.map v z) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aS.map a_c v).obj (RT.objOf z) :=
            (RT.naturality v).app (show ULift.{u + 1} (Discrete (RT.space.obj W₁)) from ⟨⟨z⟩⟩)
          let oz := RT.objOf z
          let oz' := RT.objOf (RT.space.map v z)
          let t₁ : W₁.unop ⟶ T := oz.snd.down.as
          let t₂ : W₂.unop ⟶ T := oz'.snd.down.as
          have hfst_eq : (mkObjW c RT W₂.unop (RT.space.map v z)).fst =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (aS.map.vcomp p) r v).obj
                (mkObjW c RT W₁.unop z)).fst := by
            apply ULift.ext; apply Discrete.ext
            exact Discrete.eq_of_hom eRT.hom.fst
          have ht₂_eq : t₂ = v.unop ≫ t₁ := Discrete.eq_of_hom eRT.hom.snd
          have heRT_snd_eq : oz'.snd =
              ((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj oz.snd := by
            apply ULift.ext; apply Discrete.ext; exact ht₂_eq
          have hsnd_eq : (mkObjW c RT W₂.unop (RT.space.map v z)).snd =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (aS.map.vcomp p) r v).obj
                (mkObjW c RT W₁.unop z)).snd := by
            apply ULift.ext; apply Discrete.ext
            change t₂ ≫ c.snd.down.as = v.unop ≫ (t₁ ≫ c.snd.down.as)
            rw [ht₂_eq, Category.assoc]
          refine ⟨CategoricalPullback.mkIso (eqToIso hfst_eq) (eqToIso hsnd_eq) ?_⟩
          have heRT_w := eRT.hom.w
          have heRT_fst : eRT.hom.fst = eqToHom hfst_eq := Discrete.hom_eq
          have heRT_snd : eRT.hom.snd = eqToHom heRT_snd_eq := Discrete.hom_eq
          rw [heRT_fst, heRT_snd] at heRT_w
          have h_ac_inv : (a_c.naturality v.toLoc).inv.toNatTrans.app oz.snd =
              (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                (eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁)) ≫
              ((mComp t₁.op v).inv.app c).fst ≫
              eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst (v.unop ≫ t₁)).symm := by
            have heq1 : eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁) = 𝟙 _ := rfl
            have heq2 : eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst (v.unop ≫ t₁)).symm = 𝟙 _ := rfl
            erw [heq1, heq2, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
            rfl
          have hmComp_w := ((mComp t₁.op v).inv.app c).w
          have h_ac_nat_eq : (a_c.app ⟨W₂⟩).toFunctor.map (eqToHom heRT_snd_eq) ≫
              eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst (v.unop ≫ t₁)) =
              eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂) ≫
              eqToHom (congrArg (fun f : W₂.unop ⟶ T => ((M f.op).obj c).fst) ht₂_eq) :=
            map_eqToHom_comp_eq (a_c.app ⟨W₂⟩).toFunctor
              (fun f : W₂.unop ⟶ T => (⟨⟨f⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨W₂⟩))
              (fun f : W₂.unop ⟶ T => ((M f.op).obj c).fst)
              (fun f => yonedaEquiv_inverse_obj T W₂.unop S c.fst f) ht₂_eq
          have hcomp_nat : ((aS.map.vcomp p).naturality v.toLoc).hom.toNatTrans.app oz.fst =
              (p.app ⟨W₂⟩).toFunctor.map ((aS.map.naturality v.toLoc).hom.toNatTrans.app oz.fst) ≫
                (p.naturality v.toLoc).hom.toNatTrans.app ((aS.map.app ⟨W₁⟩).toFunctor.obj oz.fst) :=
            Pseudofunctor.StrongTrans.comp_naturality_hom_app aS.map p v.toLoc oz.fst
          have hp_nat_iso := (p.naturality v.toLoc).hom.toNatTrans.naturality
            (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁))
          have h_c_eq : eqToHom (congrArg (fun f : W₂.unop ⟶ T => (p.app ⟨W₂⟩).toFunctor.obj ((M f.op).obj c).fst) ht₂_eq) ≫
              ((M (v.unop ≫ t₁).op).obj c).iso.hom =
              ((M t₂.op).obj c).iso.hom ≫
              eqToHom (congrArg (fun f : W₂.unop ⟶ T => (r.app ⟨W₂⟩).toFunctor.obj ((M f.op).obj c).snd) ht₂_eq) :=
            eqToHom_comp_iso_hom
              (fun f : W₂.unop ⟶ T => (p.app ⟨W₂⟩).toFunctor.obj ((M f.op).obj c).fst)
              (fun f : W₂.unop ⟶ T => (r.app ⟨W₂⟩).toFunctor.obj ((M f.op).obj c).snd)
              (fun f : W₂.unop ⟶ T => ((M f.op).obj c).iso) ht₂_eq
          change (((aS.map.vcomp p).app ⟨W₂⟩).toFunctor.map (eqToHom hfst_eq)) ≫
              (((aS.map.vcomp p).naturality v.toLoc).hom.toNatTrans.app oz.fst ≫
                (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                  ((p.app ⟨W₁⟩).toFunctor.map (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁)) ≫
                    ((M t₁.op).obj c).iso.hom) ≫
                (r.naturality v.toLoc).inv.toNatTrans.app ((M t₁.op).obj c).snd) =
              ((p.app ⟨W₂⟩).toFunctor.map (oz'.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂)) ≫
                ((M t₂.op).obj c).iso.hom) ≫
              (r.app ⟨W₂⟩).toFunctor.map (eqToHom hsnd_eq)
          have hstep1 : (p.naturality v.toLoc).hom.toNatTrans.app ((aS.map.app ⟨W₁⟩).toFunctor.obj oz.fst) ≫
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                ((p.app ⟨W₁⟩).toFunctor.map (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁))) =
              (p.app ⟨W₂⟩).toFunctor.map
                ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                  (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁))) ≫
              (p.naturality v.toLoc).hom.toNatTrans.app ((M t₁.op).obj c).fst := hp_nat_iso.symm
          have h1_assoc : (p.naturality v.toLoc).hom.toNatTrans.app ((aS.map.app ⟨W₁⟩).toFunctor.obj oz.fst) ≫
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                ((p.app ⟨W₁⟩).toFunctor.map (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁)) ≫
                  ((M t₁.op).obj c).iso.hom) ≫
              (r.naturality v.toLoc).inv.toNatTrans.app ((M t₁.op).obj c).snd =
              (p.app ⟨W₂⟩).toFunctor.map
                ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                  (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁))) ≫
              (p.naturality v.toLoc).hom.toNatTrans.app ((M t₁.op).obj c).fst ≫
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map ((M t₁.op).obj c).iso.hom ≫
              (r.naturality v.toLoc).inv.toNatTrans.app ((M t₁.op).obj c).snd := by
            erw [CategoryTheory.Functor.map_comp (X.toSchPseudofunctor.map v.toLoc).toFunctor,
              Category.assoc, ← Category.assoc ((p.naturality v.toLoc).hom.toNatTrans.app _),
              hstep1, Category.assoc]
            rfl
          rw [hcomp_nat]
          erw [Category.assoc, h1_assoc]
          have hstep2 : (p.naturality v.toLoc).hom.toNatTrans.app ((M t₁.op).obj c).fst ≫
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map ((M t₁.op).obj c).iso.hom ≫
              (r.naturality v.toLoc).inv.toNatTrans.app ((M t₁.op).obj c).snd =
              (p.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).inv.app c).fst ≫
              ((M (v.unop ≫ t₁).op).obj c).iso.hom ≫
              (r.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).hom.app c).snd := by
            have hinv_cancel : ((mComp t₁.op v).inv.app c).snd ≫ ((mComp t₁.op v).hom.app c).snd = 𝟙 _ :=
              Discrete.hom_eq
            have h1 := congrArg (· ≫ (r.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).hom.app c).snd) hmComp_w
            simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hinv_cancel,
              CategoryTheory.Functor.map_id, Category.comp_id] at h1
            exact h1.symm
          erw [hstep2]
          have hstep3 : (p.app ⟨W₂⟩).toFunctor.map
                ((aS.map.app ⟨W₂⟩).toFunctor.map (eqToHom hfst_eq)) ≫
              (p.app ⟨W₂⟩).toFunctor.map ((aS.map.naturality v.toLoc).hom.toNatTrans.app oz.fst) ≫
              (p.app ⟨W₂⟩).toFunctor.map
                ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                  (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁))) ≫
              (p.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).inv.app c).fst =
              (p.app ⟨W₂⟩).toFunctor.map (oz'.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂)) ≫
              eqToHom (congrArg (fun f : W₂.unop ⟶ T => (p.app ⟨W₂⟩).toFunctor.obj ((M f.op).obj c).fst) ht₂_eq) := by
            have h3_S : (aS.map.app ⟨W₂⟩).toFunctor.map (eqToHom hfst_eq) ≫
                (aS.map.naturality v.toLoc).hom.toNatTrans.app oz.fst ≫
                (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                  (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁)) ≫
                ((mComp t₁.op v).inv.app c).fst =
                (oz'.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂)) ≫
                eqToHom (congrArg (fun f : W₂.unop ⟶ T => ((M f.op).obj c).fst) ht₂_eq) := by
              have h1 := congrArg (· ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst (v.unop ≫ t₁))) heRT_w
              have h1R : (oz'.iso.hom ≫ (a_c.app ⟨W₂⟩).toFunctor.map (eqToHom heRT_snd_eq)) ≫
                  eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst (v.unop ≫ t₁)) =
                  (oz'.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂)) ≫
                  eqToHom (congrArg (fun f : W₂.unop ⟶ T => ((M f.op).obj c).fst) ht₂_eq) := by
                rw [Category.assoc, h_ac_nat_eq]
                exact (Category.assoc _ _ _).symm
              have h1L : (aS.map.app ⟨W₂⟩).toFunctor.map (eqToHom hfst_eq) ≫
                  (aS.map.naturality v.toLoc).hom.toNatTrans.app oz.fst ≫
                  (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                    (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁)) ≫
                  ((mComp t₁.op v).inv.app c).fst =
                  ((aS.map.app ⟨W₂⟩).toFunctor.map (eqToHom hfst_eq) ≫
                    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} aS.map a_c v).obj (RT.objOf z)).iso.hom) ≫
                  eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst (v.unop ≫ t₁)) := by
                change _ = ((aS.map.app ⟨W₂⟩).toFunctor.map (eqToHom hfst_eq) ≫
                    ((aS.map.naturality v.toLoc).hom.toNatTrans.app oz.fst ≫
                      (S.toSchPseudofunctor.map v.toLoc).toFunctor.map oz.iso.hom ≫
                      (a_c.naturality v.toLoc).inv.toNatTrans.app oz.snd)) ≫
                  eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst (v.unop ≫ t₁))
                have he1 : eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁) = 𝟙 _ := rfl
                have he2 : eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst (v.unop ≫ t₁)) = 𝟙 _ := rfl
                erw [h_ac_inv, he1, he2, CategoryTheory.Functor.map_id, Category.id_comp]
                repeat erw [Category.comp_id]
                rfl
              exact h1L.trans (h1.trans h1R)
            calc _ = (p.app ⟨W₂⟩).toFunctor.map
                  ((aS.map.app ⟨W₂⟩).toFunctor.map (eqToHom hfst_eq) ≫
                    (aS.map.naturality v.toLoc).hom.toNatTrans.app oz.fst ≫
                    (S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                      (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁)) ≫
                    ((mComp t₁.op v).inv.app c).fst) := by
                  erw [← (p.app ⟨W₂⟩).toFunctor.map_comp, ← (p.app ⟨W₂⟩).toFunctor.map_comp,
                    ← (p.app ⟨W₂⟩).toFunctor.map_comp]
              _ = (p.app ⟨W₂⟩).toFunctor.map
                  ((oz'.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂)) ≫
                    eqToHom (congrArg (fun f : W₂.unop ⟶ T => ((M f.op).obj c).fst) ht₂_eq)) :=
                  congrArg (p.app ⟨W₂⟩).toFunctor.map h3_S
              _ = _ := by
                  erw [CategoryTheory.Functor.map_comp (p.app ⟨W₂⟩).toFunctor
                    (oz'.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂)),
                    CategoryTheory.eqToHom_map]
          have hreassoc4 : ∀ {a b c d e f : X.toSchPseudofunctor.obj ⟨W₂⟩}
              (f₁ : a ⟶ b) (f₂ : b ⟶ c) (f₃ : c ⟶ d) (f₄ : d ⟶ e) (f₅ : e ⟶ f),
              f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ f₅ :=
            fun _ _ _ _ _ => by simp only [Category.assoc]
          have hA : (p.app ⟨W₂⟩).toFunctor.map ((aS.map.app ⟨W₂⟩).toFunctor.map (eqToHom hfst_eq)) ≫
                (p.app ⟨W₂⟩).toFunctor.map ((aS.map.naturality v.toLoc).hom.toNatTrans.app oz.fst) ≫
                (p.app ⟨W₂⟩).toFunctor.map
                  ((S.toSchPseudofunctor.map v.toLoc).toFunctor.map
                    (oz.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₁.unop S c.fst t₁))) ≫
                (p.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).inv.app c).fst ≫
                ((M (v.unop ≫ t₁).op).obj c).iso.hom ≫
                (r.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).hom.app c).snd =
              ((p.app ⟨W₂⟩).toFunctor.map (oz'.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂)) ≫
                  eqToHom (congrArg (fun f : W₂.unop ⟶ T => (p.app ⟨W₂⟩).toFunctor.obj ((M f.op).obj c).fst) ht₂_eq)) ≫
                ((M (v.unop ≫ t₁).op).obj c).iso.hom ≫
                (r.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).hom.app c).snd := by
            refine (hreassoc4 _ _ _ _ _).trans ?_
            rw [hstep3]
          have hB : ((p.app ⟨W₂⟩).toFunctor.map (oz'.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂)) ≫
                  eqToHom (congrArg (fun f : W₂.unop ⟶ T => (p.app ⟨W₂⟩).toFunctor.obj ((M f.op).obj c).fst) ht₂_eq)) ≫
                ((M (v.unop ≫ t₁).op).obj c).iso.hom ≫
                (r.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).hom.app c).snd =
              ((p.app ⟨W₂⟩).toFunctor.map (oz'.iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W₂.unop S c.fst t₂)) ≫
                  ((M t₂.op).obj c).iso.hom) ≫
                (r.app ⟨W₂⟩).toFunctor.map (eqToHom hsnd_eq) := by
            have h_c_eq' : eqToHom (congrArg (fun f : W₂.unop ⟶ T => (p.app ⟨W₂⟩).toFunctor.obj ((M f.op).obj c).fst) ht₂_eq) ≫
                ((M (v.unop ≫ t₁).op).obj c).iso.hom ≫
                (r.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).hom.app c).snd =
                ((M t₂.op).obj c).iso.hom ≫
                eqToHom (congrArg (fun f : W₂.unop ⟶ T => (r.app ⟨W₂⟩).toFunctor.obj ((M f.op).obj c).snd) ht₂_eq) ≫
                (r.app ⟨W₂⟩).toFunctor.map ((mComp t₁.op v).hom.app c).snd := by
              rw [← Category.assoc, h_c_eq, Category.assoc]
            rw [Category.assoc]
            erw [h_c_eq', ← Category.assoc]
            congr 1
            rw [← CategoryTheory.eqToHom_map (r.app ⟨W₂⟩).toFunctor
              (congrArg (fun f : W₂.unop ⟶ T => ((M f.op).obj c).snd) ht₂_eq),
              ← CategoryTheory.Functor.map_comp]
            congr 1
          exact hA.trans hB }
    refine ⟨ψ, fun W z => rfl, fun W z => ?_⟩
    have := RW.isEquivalence (op W)
    have eRW : RW.objOf (RW.pointOf (mkObjW c RT W z)) ≅ mkObjW c RT W z :=
      (RW.equiv (op W)).asEquivalence.counitIso.app (mkObjW c RT W z)
    have eGlob : toGlob (RW.objOf (RW.pointOf (mkObjW c RT W z))) ≅ toGlob (mkObjW c RT W z) :=
      CategoricalPullback.mkIso ((aS.map.app ⟨op W⟩).toFunctor.mapIso (asIso eRW.hom.fst))
        (asIso eRW.hom.snd) eRW.hom.w
    exact ⟨eGlob ≪≫ Classical.choice (hmkObjW_glob c RT W z)⟩
  -- `Small.{u}` for isomorphism classes in every fibre `D b`.
  have hSmall : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid (D b))) := by
    intro b
    let T : Scheme.{u} := b.unop
    let Q := Quotient (isIsomorphicSetoid (D b))
    have hex : ∀ q : Q, ∃ (fc : GoodCover T) (y : RW.space.obj (op (coverScheme fc.1))),
        Nonempty (toGlob (RW.objOf y) ≅ (M (coverMap fc.1).op).obj (Quotient.out q)) := by
      intro q
      let c : D b := Quotient.out q
      let a_c : StackInGroupoids.Hom (schemeStack T) S :=
        (StackInGroupoids.yonedaEquiv T S).inverse.obj c.fst
      obtain ⟨RT, π, hSm, hSurj⟩ := exists_smooth_surj_etale_presentation aS a_c
      obtain ⟨ψ, _, hψ⟩ := hLift c RT
      let eT : π.U ⟶ T := yoneda.preimage (π.a ≫ RT.toBase)
      have : Smooth eT := hSm
      have : Surjective eT := hSurj
      obtain ⟨fc, hcov, hhcov⟩ := exists_goodCover_factor eT
      let z_cov : RT.space.obj (op (coverScheme fc.1)) := π.a.app (op (coverScheme fc.1)) hcov
      have hz_base : RT.toBase.app (op (coverScheme fc.1)) z_cov = coverMap fc.1 := by
        have h1 : (π.a ≫ RT.toBase).app (op (coverScheme fc.1)) hcov =
            (yoneda.map eT).app (op (coverScheme fc.1)) hcov := by
          rw [yoneda.map_preimage]
        simpa [z_cov, hhcov] using h1
      refine ⟨fc, ψ.app (op (coverScheme fc.1)) z_cov, ?_⟩
      obtain ⟨e1⟩ := hψ (coverScheme fc.1) z_cov
      rw [hz_base] at e1
      exact ⟨e1⟩
    choose fc y hy using hex
    let encode : Q → Σ c : GoodCover T, RW.space.obj (op (coverScheme c.1)) :=
      fun q => ⟨fc q, y q⟩
    have hinj : Function.Injective encode := by
      intro q₁ q₂ hq
      have ⟨hfc, hy_eq⟩ := Sigma.mk.inj_iff.1 hq
      let fc₀ := fc q₁
      have : Flat (coverMap fc₀.1) := fc₀.2.1
      have : LocallyOfFinitePresentation (coverMap fc₀.1) := fc₀.2.2.1
      have : Surjective (coverMap fc₀.1) := fc₀.2.2.2
      have hiso_pull : Nonempty ((M (coverMap fc₀.1).op).obj (Quotient.out q₁) ≅
          (M (coverMap fc₀.1).op).obj (Quotient.out q₂)) := by
        have hstep : ∀ (c₁ c₂ : GoodCover T)
            (y₁ : RW.space.obj (op (coverScheme c₁.1)))
            (y₂ : RW.space.obj (op (coverScheme c₂.1))),
            c₁ = c₂ → HEq y₁ y₂ →
            Nonempty (toGlob (RW.objOf y₁) ≅ (M (coverMap c₁.1).op).obj (Quotient.out q₁)) →
            Nonempty (toGlob (RW.objOf y₂) ≅ (M (coverMap c₂.1).op).obj (Quotient.out q₂)) →
            Nonempty ((M (coverMap c₁.1).op).obj (Quotient.out q₁) ≅
              (M (coverMap c₁.1).op).obj (Quotient.out q₂)) := by
          rintro c₁ _ y₁ _ rfl rfl ⟨e₁⟩ ⟨e₂⟩
          exact ⟨e₁.symm ≪≫ e₂⟩
        exact hstep (fc q₁) (fc q₂) (y q₁) (y q₂) hfc hy_eq (hy q₁) (hy q₂)
      let S_fib : StackInGroupoids.{u} := twoFibreProductStack p r
      obtain ⟨e_glob⟩ := nonempty_iso_of_fppf_singleton_of_thin S_fib hThin (coverMap fc₀.1) hiso_pull
      have hquot : Quotient.mk (isIsomorphicSetoid (D b)) (Quotient.out q₁) =
          Quotient.mk (isIsomorphicSetoid (D b)) (Quotient.out q₂) :=
        Quotient.sound ⟨e_glob⟩
      simpa only [Quotient.out_eq] using hquot
    exact small_of_injective hinj
  have := hSmall
  -- Apply `Stacks04S6Bridge.isAlgebraicSpace_of_smooth_surjective_spaceRep_chart` to `P`.
  let P : SchemePresheaf.{u} := isoClassPresheaf D M mId mComp
  have hP_sheaf : Presieve.IsSheaf Scheme.fppfTopology P :=
    iso_class_presheaf_two_fibre_product_isSheaf_of_thin p r hThin
  let q_RW : RW.space ⟶ P :=
    { app := fun b => TypeCat.ofHom fun x => isoClass M mId mComp (toGlob (RW.objOf x))
      naturality := fun b b' v => by
        ext x
        change isoClass M mId mComp (toGlob (RW.objOf (RW.space.map v x))) =
          P.map v (isoClass M mId mComp (toGlob (RW.objOf x)))
        rw [map_isoClass M mId mComp v (toGlob (RW.objOf x)), isoClass_eq_iff M mId mComp]
        let e1 : RW.objOf (RW.space.map v x) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (aS.map.vcomp p) r v).obj (RW.objOf x) :=
          (RW.naturality v).app (show ULift.{u + 1} (Discrete (RW.space.obj b)) from ⟨⟨x⟩⟩)
        let e1g : toGlob (RW.objOf (RW.space.map v x)) ≅
            toGlob ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (aS.map.vcomp p) r v).obj (RW.objOf x)) :=
          CategoricalPullback.mkIso ((aS.map.app ⟨b'⟩).toFunctor.mapIso (asIso e1.hom.fst))
            (asIso e1.hom.snd) e1.hom.w
        exact ⟨e1g ≪≫ Classical.choice (htoGlob_map v (RW.objOf x))⟩ }
  obtain ⟨V, aV, haV⟩ := RW.isAlgebraicSpace.exists_etaleAtlas
  let q : yoneda.obj V ⟶ P := aV ≫ q_RW
  have hRep : ∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ P),
      ∃ (A : Scheme.{u}ᵒᵖ ⥤ Type u) (p₁ : A ⟶ yoneda.obj V) (p₂ : A ⟶ yoneda.obj T),
        IsPullback p₁ p₂ q g ∧
        Presieve.IsSheaf Scheme.fppfTopology A ∧
        (∃ (E : Scheme.{u}) (aE : yoneda.obj E ⟶ A),
          MorphismProperty.presheaf @Etale.{u} aE ∧
          MorphismProperty.presheaf @Surjective.{u} aE ∧
          Smooth (yoneda.preimage (aE ≫ p₂)) ∧
          Surjective (yoneda.preimage (aE ≫ p₂))) := by
    intro T g
    obtain ⟨c, hc⟩ := exists_isoClass_eq M mId mComp (yonedaEquiv g)
    let a_c : StackInGroupoids.Hom (schemeStack T) S :=
      (StackInGroupoids.yonedaEquiv T S).inverse.obj c.fst
    obtain ⟨RT, π_sm, hSm, hSurj⟩ := exists_smooth_surj_etale_presentation aS a_c
    obtain ⟨ψ, hψ_def, hψ⟩ := hLift c RT
    -- Prove `IsPullback ψ RT.toBase q_RW g`.
    have hpb_RT : IsPullback ψ RT.toBase q_RW g := by
      have hcomm : ψ ≫ q_RW = RT.toBase ≫ g := by
        ext W z
        change isoClass M mId mComp (toGlob (RW.objOf (ψ.app W z))) =
          g.app W (RT.toBase.app W z)
        have hg_app : g.app W (RT.toBase.app W z) =
            P.map (RT.toBase.app W z).op (yonedaEquiv g) := by
          have := g.naturality_apply (RT.toBase.app W z).op (𝟙 T)
          simpa [yonedaEquiv] using this
        rw [hg_app, ← hc, map_isoClass M mId mComp (RT.toBase.app W z).op c,
          isoClass_eq_iff M mId mComp]
        exact hψ W.unop z
      -- Pointwise bijection at every `W : Scheme.{u}`!
      have hbi : ∀ (W : Scheme.{u}) (y : RW.space.obj (op W)) (t : W ⟶ T),
          q_RW.app (op W) y = g.app (op W) t →
          ∃! z : RT.space.obj (op W), ψ.app (op W) z = y ∧ RT.toBase.app (op W) z = t := by
        intro W y t hyt
        have hg_app : g.app (op W) t = isoClass M mId mComp ((M t.op).obj c) := by
          have h1 : g.app (op W) t = P.map t.op (yonedaEquiv g) := by
            have := g.naturality_apply t.op (𝟙 T)
            simpa [yonedaEquiv] using this
          rw [h1, ← hc, map_isoClass M mId mComp t.op c]
        rw [hg_app] at hyt
        obtain ⟨eD⟩ := (isoClass_eq_iff M mId mComp).1 hyt
        -- `eD : toGlob (RW.objOf y) ≅ (M t.op).obj c` in `D (op W)`.
        have h_ac : (a_c.app ⟨op W⟩).toFunctor.obj ⟨⟨t⟩⟩ = ((M t.op).obj c).fst :=
          yonedaEquiv_inverse_obj T W S c.fst t
        let oRT : CategoricalPullback (aS.map.app ⟨op W⟩).toFunctor (a_c.app ⟨op W⟩).toFunctor :=
          ⟨(RW.objOf y).fst, ⟨⟨t⟩⟩, asIso eD.hom.fst ≪≫ eqToIso h_ac.symm⟩
        let z₀ : RT.space.obj (op W) := RT.pointOf oRT
        have hz₀_base : RT.toBase.app (op W) z₀ = t := by
          change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op W) (RT.objOf z₀).snd = t
          have := RT.isEquivalence (op W)
          exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T)
            ((RT.equiv (op W)).asEquivalence.counitIso.app oRT).hom.snd
        have hz₀_ψ : ψ.app (op W) z₀ = y := by
          rw [hψ_def W z₀, ← RW.pointOf_objOf y, RW.pointOf_eq_iff]
          have := RT.isEquivalence (op W)
          have eRT : RT.objOf z₀ ≅ oRT := (RT.equiv (op W)).asEquivalence.counitIso.app oRT
          have hfst_eq : (RT.objOf z₀).fst = (RW.objOf y).fst := by
            apply ULift.ext; apply Discrete.ext; exact Discrete.eq_of_hom eRT.hom.fst
          have ht'_eq : (RT.objOf z₀).snd.down.as = t := Discrete.eq_of_hom eRT.hom.snd
          have hsnd_eq : (mkObjW c RT W z₀).snd = (RW.objOf y).snd := by
            have h1 : ((M t.op).obj c).snd = (RW.objOf y).snd := by
              apply ULift.ext; apply Discrete.ext; exact (Discrete.eq_of_hom eD.hom.snd).symm
            change ((M (RT.objOf z₀).snd.down.as.op).obj c).snd = _
            rw [ht'_eq]; exact h1
          refine ⟨CategoricalPullback.mkIso (eqToIso hfst_eq) (eqToIso hsnd_eq) ?_⟩
          have heRT_w := eRT.hom.w
          have heRT_fst : eRT.hom.fst = eqToHom hfst_eq := Discrete.hom_eq
          have heRT_snd_eq : (RT.objOf z₀).snd = oRT.snd := by
            apply ULift.ext; apply Discrete.ext; exact ht'_eq
          have heRT_snd : eRT.hom.snd = eqToHom heRT_snd_eq := Discrete.hom_eq
          rw [heRT_fst, heRT_snd] at heRT_w
          have h_ac_eq : (a_c.app ⟨op W⟩).toFunctor.map (eqToHom heRT_snd_eq) ≫ eqToHom h_ac =
              eqToHom (yonedaEquiv_inverse_obj T W S c.fst (RT.objOf z₀).snd.down.as) ≫
              eqToHom (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht'_eq) :=
            map_eqToHom_comp_eq (a_c.app ⟨op W⟩).toFunctor
              (fun f : W ⟶ T => (⟨⟨f⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩))
              (fun f : W ⟶ T => ((M f.op).obj c).fst)
              (fun f => yonedaEquiv_inverse_obj T W S c.fst f) ht'_eq
          have h_S : (aS.map.app ⟨op W⟩).toFunctor.map (eqToHom hfst_eq) ≫ eD.hom.fst =
              ((RT.objOf z₀).iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W S c.fst (RT.objOf z₀).snd.down.as)) ≫
              eqToHom (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht'_eq) := by
            have h1 := congrArg (· ≫ eqToHom h_ac) heRT_w
            dsimp only [oRT] at h1
            simp only [Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc] at h1
            rw [eqToHom_trans, eqToHom_refl, Category.comp_id, h_ac_eq] at h1
            exact h1.trans (Category.assoc _ _ _).symm
          have h_p := congrArg ((p.app ⟨op W⟩).toFunctor.map) h_S
          have h_p' : (p.app ⟨op W⟩).toFunctor.map ((aS.map.app ⟨op W⟩).toFunctor.map (eqToHom hfst_eq)) ≫
              (p.app ⟨op W⟩).toFunctor.map eD.hom.fst =
              (p.app ⟨op W⟩).toFunctor.map ((RT.objOf z₀).iso.hom ≫
                eqToHom (yonedaEquiv_inverse_obj T W S c.fst (RT.objOf z₀).snd.down.as)) ≫
              eqToHom (congrArg (fun f : W ⟶ T => (p.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).fst) ht'_eq) := by
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h_p
            erw [CategoryTheory.eqToHom_map (p.app ⟨op W⟩).toFunctor
              (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht'_eq)] at h_p
            exact h_p
          have h_c_eq : eqToHom (congrArg (fun f : W ⟶ T => (p.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).fst) ht'_eq) ≫
              ((M t.op).obj c).iso.hom =
              ((M (RT.objOf z₀).snd.down.as.op).obj c).iso.hom ≫
              eqToHom (congrArg (fun f : W ⟶ T => (r.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).snd) ht'_eq) :=
            eqToHom_comp_iso_hom
              (fun f : W ⟶ T => (p.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).fst)
              (fun f : W ⟶ T => (r.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).snd)
              (fun f : W ⟶ T => ((M f.op).obj c).iso) ht'_eq
          change (p.app ⟨op W⟩).toFunctor.map ((aS.map.app ⟨op W⟩).toFunctor.map (eqToHom hfst_eq)) ≫
              (RW.objOf y).iso.hom =
            ((p.app ⟨op W⟩).toFunctor.map
                ((RT.objOf z₀).iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W S c.fst (RT.objOf z₀).snd.down.as)) ≫
              ((M (RT.objOf z₀).snd.down.as.op).obj c).iso.hom) ≫
            (r.app ⟨op W⟩).toFunctor.map (eqToHom hsnd_eq)
          have heD_w := eD.hom.w
          have heD_inv : (r.app ⟨op W⟩).toFunctor.map eD.hom.snd ≫
              (r.app ⟨op W⟩).toFunctor.map (eqToHom (by
                apply ULift.ext; apply Discrete.ext; exact (Discrete.eq_of_hom eD.hom.snd).symm)) = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp]
            have : eD.hom.snd ≫ eqToHom (by
                apply ULift.ext; apply Discrete.ext; exact (Discrete.eq_of_hom eD.hom.snd).symm) = 𝟙 _ :=
              Discrete.hom_eq
            rw [this, CategoryTheory.Functor.map_id]
          have h_rw_iso : (RW.objOf y).iso.hom =
              (p.app ⟨op W⟩).toFunctor.map eD.hom.fst ≫ ((M t.op).obj c).iso.hom ≫
              (r.app ⟨op W⟩).toFunctor.map (eqToHom (by
                apply ULift.ext; apply Discrete.ext; exact (Discrete.eq_of_hom eD.hom.snd).symm)) := by
            have h1 := congrArg (· ≫ (r.app ⟨op W⟩).toFunctor.map (eqToHom (by
                apply ULift.ext; apply Discrete.ext; exact (Discrete.eq_of_hom eD.hom.snd).symm))) heD_w
            simp only [Category.assoc, heD_inv, Category.comp_id] at h1
            exact h1.symm
          rw [h_rw_iso, ← Category.assoc, h_p', Category.assoc]
          have h_c_eq' : eqToHom (congrArg (fun f : W ⟶ T => (p.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).fst) ht'_eq) ≫
              ((M t.op).obj c).iso.hom ≫
              (r.app ⟨op W⟩).toFunctor.map (eqToHom (by
                apply ULift.ext; apply Discrete.ext; exact (Discrete.eq_of_hom eD.hom.snd).symm)) =
              ((M (RT.objOf z₀).snd.down.as.op).obj c).iso.hom ≫
              eqToHom (congrArg (fun f : W ⟶ T => (r.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).snd) ht'_eq) ≫
              (r.app ⟨op W⟩).toFunctor.map (eqToHom (by
                apply ULift.ext; apply Discrete.ext; exact (Discrete.eq_of_hom eD.hom.snd).symm)) := by
            rw [← Category.assoc, h_c_eq, Category.assoc]
          erw [h_c_eq', ← Category.assoc]
          congr 1
          rw [← CategoryTheory.eqToHom_map (r.app ⟨op W⟩).toFunctor
            (congrArg (fun f : W ⟶ T => ((M f.op).obj c).snd) ht'_eq),
            ← CategoryTheory.Functor.map_comp]
          congr 1
          exact Discrete.hom_eq
        refine ⟨z₀, ⟨hz₀_ψ, hz₀_base⟩, fun z' ⟨hz'_ψ, hz'_base⟩ => ?_⟩
        rw [← RT.pointOf_objOf z', ← RT.pointOf_objOf z₀, RT.pointOf_eq_iff]
        have hpt_eq : RW.pointOf (mkObjW c RT W z') = RW.pointOf (mkObjW c RT W z₀) := by
          rw [← hψ_def W z', ← hψ_def W z₀, hz'_ψ, hz₀_ψ]
        obtain ⟨eRW⟩ := RW.pointOf_eq_iff.1 hpt_eq
        have hfst_eq : (RT.objOf z').fst = (RT.objOf z₀).fst := by
          apply ULift.ext; apply Discrete.ext; exact Discrete.eq_of_hom eRW.hom.fst
        have hsnd_eq : (RT.objOf z').snd = (RT.objOf z₀).snd := by
          apply ULift.ext; apply Discrete.ext; exact hz'_base.trans hz₀_base.symm
        refine ⟨CategoricalPullback.mkIso (eqToIso hfst_eq) (eqToIso hsnd_eq) ?_⟩
        let t' : W ⟶ T := (RT.objOf z').snd.down.as
        let t₀ : W ⟶ T := (RT.objOf z₀).snd.down.as
        have ht_eq : t' = t₀ := hz'_base.trans hz₀_base.symm
        let φ₁ : (aS.map.app ⟨op W⟩).toFunctor.obj (RT.objOf z').fst ⟶ ((M t'.op).obj c).fst :=
          (RT.objOf z').iso.hom ≫ eqToHom (yonedaEquiv_inverse_obj T W S c.fst t')
        let φ₂ : (aS.map.app ⟨op W⟩).toFunctor.obj (RT.objOf z').fst ⟶ ((M t'.op).obj c).fst :=
          (aS.map.app ⟨op W⟩).toFunctor.map (eqToHom hfst_eq) ≫ (RT.objOf z₀).iso.hom ≫
            eqToHom (yonedaEquiv_inverse_obj T W S c.fst t₀) ≫
            eqToHom (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht_eq.symm)
        let m₁ : toGlob (mkObjW c RT W z') ⟶ (M t'.op).obj c :=
          ⟨φ₁, 𝟙 _, by
            change (p.app ⟨op W⟩).toFunctor.map φ₁ ≫ ((M t'.op).obj c).iso.hom =
              ((p.app ⟨op W⟩).toFunctor.map φ₁ ≫ ((M t'.op).obj c).iso.hom) ≫
                (r.app ⟨op W⟩).toFunctor.map (𝟙 _)
            rw [CategoryTheory.Functor.map_id, Category.comp_id]⟩
        let m₂ : toGlob (mkObjW c RT W z') ⟶ (M t'.op).obj c :=
          ⟨φ₂, 𝟙 _, by
            have heRW_fst : eRW.hom.fst = eqToHom hfst_eq := Discrete.hom_eq
            have heRW_w := eRW.hom.w
            rw [heRW_fst] at heRW_w
            have h_c_eq : eqToHom (congrArg (fun f : W ⟶ T => (p.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).fst) ht_eq.symm) ≫
                ((M t'.op).obj c).iso.hom =
                ((M t₀.op).obj c).iso.hom ≫
                eqToHom (congrArg (fun f : W ⟶ T => (r.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).snd) ht_eq.symm) :=
              eqToHom_comp_iso_hom
                (fun f : W ⟶ T => (p.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).fst)
                (fun f : W ⟶ T => (r.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).snd)
                (fun f : W ⟶ T => ((M f.op).obj c).iso) ht_eq.symm
            change (p.app ⟨op W⟩).toFunctor.map φ₂ ≫ ((M t'.op).obj c).iso.hom =
              ((p.app ⟨op W⟩).toFunctor.map φ₁ ≫ ((M t'.op).obj c).iso.hom) ≫
                (r.app ⟨op W⟩).toFunctor.map (𝟙 _)
            rw [CategoryTheory.Functor.map_id, Category.comp_id]
            dsimp only [φ₂]
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
              CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
            erw [CategoryTheory.eqToHom_map (p.app ⟨op W⟩).toFunctor
              (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht_eq.symm), h_c_eq]
            have h1 : (p.app ⟨op W⟩).toFunctor.map ((aS.map.app ⟨op W⟩).toFunctor.map (eqToHom hfst_eq)) ≫
                (p.app ⟨op W⟩).toFunctor.map (RT.objOf z₀).iso.hom ≫
                (p.app ⟨op W⟩).toFunctor.map (eqToHom (yonedaEquiv_inverse_obj T W S c.fst t₀)) ≫
                ((M t₀.op).obj c).iso.hom =
                ((p.app ⟨op W⟩).toFunctor.map φ₁ ≫ ((M t'.op).obj c).iso.hom) ≫
                (r.app ⟨op W⟩).toFunctor.map eRW.hom.snd := by
              change (p.app ⟨op W⟩).toFunctor.map ((aS.map.app ⟨op W⟩).toFunctor.map (eqToHom hfst_eq)) ≫
                  ((p.app ⟨op W⟩).toFunctor.map ((RT.objOf z₀).iso.hom ≫
                      eqToHom (yonedaEquiv_inverse_obj T W S c.fst t₀)) ≫
                    ((M t₀.op).obj c).iso.hom) =
                ((p.app ⟨op W⟩).toFunctor.map φ₁ ≫ ((M t'.op).obj c).iso.hom) ≫
                  (r.app ⟨op W⟩).toFunctor.map eRW.hom.snd at heRW_w
              rw [CategoryTheory.Functor.map_comp (p.app ⟨op W⟩).toFunctor] at heRW_w
              erw [Category.assoc] at heRW_w
              exact heRW_w
            have hcancel : (r.app ⟨op W⟩).toFunctor.map eRW.hom.snd ≫
                eqToHom (congrArg (fun f : W ⟶ T => (r.app ⟨op W⟩).toFunctor.obj ((M f.op).obj c).snd) ht_eq.symm) = 𝟙 _ := by
              rw [← CategoryTheory.eqToHom_map (r.app ⟨op W⟩).toFunctor
                (congrArg (fun f : W ⟶ T => ((M f.op).obj c).snd) ht_eq.symm),
                ← CategoryTheory.Functor.map_comp]
              have : eRW.hom.snd ≫ eqToHom (congrArg (fun f : W ⟶ T => ((M f.op).obj c).snd) ht_eq.symm) = 𝟙 _ :=
                Discrete.hom_eq
              rw [this, CategoryTheory.Functor.map_id]
            have hreassoc : ∀ {a b c d e f : X.toSchPseudofunctor.obj ⟨op W⟩}
                (f₁ : a ⟶ b) (f₂ : b ⟶ c) (f₃ : c ⟶ d) (f₄ : d ⟶ e) (f₅ : e ⟶ f),
                f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ = (f₁ ≫ f₂ ≫ f₃ ≫ f₄) ≫ f₅ :=
              fun _ _ _ _ _ => by simp only [Category.assoc]
            refine (hreassoc _ _ _ _ _).trans ?_
            rw [h1, Category.assoc, hcancel, Category.comp_id]⟩
        have hm_eq : m₁ = m₂ := (hThin (op W) _ _).allEq _ _
        have hφ_eq : φ₁ = φ₂ := congrArg (fun (m : toGlob (mkObjW c RT W z') ⟶ (M t'.op).obj c) => m.fst) hm_eq
        have h_ac_back : (a_c.app ⟨op W⟩).toFunctor.map (eqToHom hsnd_eq) ≫
            eqToHom (yonedaEquiv_inverse_obj T W S c.fst t₀) ≫
            eqToHom (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht_eq.symm) =
            eqToHom (yonedaEquiv_inverse_obj T W S c.fst t') := by
          have h1 : (a_c.app ⟨op W⟩).toFunctor.map (eqToHom hsnd_eq) ≫
              eqToHom (yonedaEquiv_inverse_obj T W S c.fst t₀) =
              eqToHom (yonedaEquiv_inverse_obj T W S c.fst t') ≫
              eqToHom (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht_eq) :=
            map_eqToHom_comp_eq (a_c.app ⟨op W⟩).toFunctor
              (fun f : W ⟶ T => (⟨⟨f⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op W⟩))
              (fun f : W ⟶ T => ((M f.op).obj c).fst)
              (fun f => yonedaEquiv_inverse_obj T W S c.fst f) ht_eq
          erw [← Category.assoc, h1, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        apply (cancel_mono (eqToHom (yonedaEquiv_inverse_obj T W S c.fst t₀) ≫
          eqToHom (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht_eq.symm))).1
        calc ((aS.map.app ⟨op W⟩).toFunctor.map (eqToHom hfst_eq) ≫ (RT.objOf z₀).iso.hom) ≫
              (eqToHom (yonedaEquiv_inverse_obj T W S c.fst t₀) ≫
                eqToHom (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht_eq.symm))
            = φ₂ := by simp only [φ₂, Category.assoc]
          _ = φ₁ := hφ_eq.symm
          _ = ((RT.objOf z').iso.hom ≫ (a_c.app ⟨op W⟩).toFunctor.map (eqToHom hsnd_eq)) ≫
              (eqToHom (yonedaEquiv_inverse_obj T W S c.fst t₀) ≫
                eqToHom (congrArg (fun f : W ⟶ T => ((M f.op).obj c).fst) ht_eq.symm)) := by
              rw [Category.assoc, h_ac_back]; rfl
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk ψ RT.toBase hcomm) fun s => ?_)
      let liftApp (W : Scheme.{u}ᵒᵖ) (x : s.pt.obj W) : RT.space.obj W :=
        (hbi W.unop (s.fst.app W x) (s.snd.app W x)
          (congrArg (fun f : s.pt ⟶ P => f.app W x) s.condition)).choose
      have hlift_spec : ∀ (W : Scheme.{u}ᵒᵖ) (x : s.pt.obj W),
          ψ.app W (liftApp W x) = s.fst.app W x ∧ RT.toBase.app W (liftApp W x) = s.snd.app W x :=
        fun W x => (hbi W.unop (s.fst.app W x) (s.snd.app W x)
          (congrArg (fun f : s.pt ⟶ P => f.app W x) s.condition)).choose_spec.1
      have hlift_uniq : ∀ (W : Scheme.{u}ᵒᵖ) (x : s.pt.obj W) (z : RT.space.obj W),
          ψ.app W z = s.fst.app W x → RT.toBase.app W z = s.snd.app W x → z = liftApp W x :=
        fun W x z h1 h2 => (hbi W.unop (s.fst.app W x) (s.snd.app W x)
          (congrArg (fun f : s.pt ⟶ P => f.app W x) s.condition)).choose_spec.2 z ⟨h1, h2⟩
      let lift : s.pt ⟶ RT.space :=
        { app := fun W => TypeCat.ofHom (liftApp W)
          naturality := fun W₁ W₂ v => by
            ext x
            refine (hlift_uniq W₂ (s.pt.map v x) (RT.space.map v (liftApp W₁ x)) ?_ ?_).symm
            · rw [ψ.naturality_apply v (liftApp W₁ x), (hlift_spec W₁ x).1]
              exact (s.fst.naturality_apply v x).symm
            · rw [RT.toBase.naturality_apply v (liftApp W₁ x), (hlift_spec W₁ x).2]
              exact (s.snd.naturality_apply v x).symm }
      refine ⟨lift, ?_, ?_, fun hl₁ hl₂ => ?_⟩
      · ext W x; exact (hlift_spec W x).1
      · ext W x; exact (hlift_spec W x).2
      · ext W x
        exact hlift_uniq W x _ (congrArg (fun f => f.app W x) hl₁) (congrArg (fun f => f.app W x) hl₂)
    -- Now let `A := pullback aV ψ`, `p₁ := pullback.fst aV ψ`, `p₂ := pullback.snd aV ψ ≫ RT.toBase`.
    let A : SchemePresheaf.{u} := pullback aV ψ
    let p₁ : A ⟶ yoneda.obj V := pullback.fst aV ψ
    let p_RT : A ⟶ RT.space := pullback.snd aV ψ
    let p₂ : A ⟶ yoneda.obj T := p_RT ≫ RT.toBase
    have hpb_A : IsPullback p₁ p₂ q g :=
      (IsPullback.of_hasPullback aV ψ).paste_vert hpb_RT
    have hA_sheaf : Presieve.IsSheaf Scheme.fppfTopology A :=
      isSheaf_pullback aV ψ
        ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).1 (IsAlgebraicSpace.yoneda_obj V).isSheaf)
        ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).1 RT.isAlgebraicSpace.isSheaf)
        ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology _).1 RW.isAlgebraicSpace.isSheaf)
    -- Pull back `aV : yoneda.obj V ⟶ RW.space` along `π_sm.a ≫ ψ : yoneda.obj π_sm.U ⟶ RW.space`.
    let E : Scheme.{u} := haV.relativelyRepresentable.pullback (π_sm.a ≫ ψ)
    let eV : E ⟶ V := haV.relativelyRepresentable.fst' (π_sm.a ≫ ψ)
    let eU : E ⟶ π_sm.U := haV.relativelyRepresentable.snd (π_sm.a ≫ ψ)
    have heU_et : Etale eU := haV.etale_snd (π_sm.a ≫ ψ)
    have heU_surj : Surjective eU := haV.surjective_snd (π_sm.a ≫ ψ)
    have hpb_E : IsPullback (yoneda.map eV) (yoneda.map eU) aV (π_sm.a ≫ ψ) :=
      haV.relativelyRepresentable.isPullback' (π_sm.a ≫ ψ)
    let aE : yoneda.obj E ⟶ A :=
      pullback.lift (yoneda.map eV) (yoneda.map eU ≫ π_sm.a)
        (by rw [Category.assoc]; exact hpb_E.w)
    have hpb_aE : IsPullback aE (yoneda.map eU) p_RT π_sm.a := by
      refine IsPullback.of_right ?_ (by dsimp only [aE, p_RT]; exact pullback.lift_snd _ _ _)
        (IsPullback.of_hasPullback aV ψ)
      have hfst : aE ≫ p₁ = yoneda.map eV := pullback.lift_fst _ _ _
      rw [hfst]
      exact hpb_E
    have haE_et : MorphismProperty.presheaf @Etale.{u} aE :=
      (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hpb_aE.flip
        π_sm.isEtaleAtlas.etale
    have haE_surj : MorphismProperty.presheaf @Surjective.{u} aE :=
      (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hpb_aE.flip
        π_sm.isEtaleAtlas.surjective
    have heT_eq : yoneda.preimage (aE ≫ p₂) = eU ≫ yoneda.preimage (π_sm.a ≫ RT.toBase) :=
      yoneda.map_injective (by
        rw [yoneda.map_preimage, CategoryTheory.Functor.map_comp, yoneda.map_preimage]
        dsimp only [p₂, p_RT, aE]
        rw [← Category.assoc, pullback.lift_snd, Category.assoc])
    have : Etale eU := heU_et
    have : Smooth (yoneda.preimage (π_sm.a ≫ RT.toBase)) := hSm
    have : Surjective eU := heU_surj
    have : Surjective (yoneda.preimage (π_sm.a ≫ RT.toBase)) := hSurj
    have hE_sm : Smooth (yoneda.preimage (aE ≫ p₂)) := by rw [heT_eq]; infer_instance
    have hE_surj : Surjective (yoneda.preimage (aE ≫ p₂)) := by rw [heT_eq]; infer_instance
    exact ⟨A, p₁, p₂, hpb_A, hA_sheaf, ⟨E, aE, haE_et, haE_surj, hE_sm, hE_surj⟩⟩
  have ⟨hP_diag, ⟨U_P, aU_P, haU_et, haU_surj⟩⟩ :=
    Stacks04S6Bridge.isAlgebraicSpace_of_smooth_surjective_spaceRep_chart P hP_sheaf V q hRep
  have hP_alg : IsAlgebraicSpace P :=
    ⟨(isSheaf_iff_isSheaf_of_type Scheme.fppfTopology P).2 hP_sheaf,
      representableDiagonal_iff_diag.2 hP_diag, ⟨U_P, aU_P, ⟨haU_et, haU_surj⟩⟩⟩
  exact spaceRep_from_isoClasses p r hP_alg hGroupoid hThin

/-- Representability of a fibre by an algebraic space descends from a field-valued extension when
the source and target stacks are algebraic. -/
@[blueprint "space_rep_descends_scheme_stack_map_rep"]
theorem spaceRep_descends_schemeStackMap_rep
    {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (hS : IsAlgebraicStack S) (hX : IsAlgebraicStack X)
    {L : Scheme.{u}} (hL : IsSpecOfField L)
    (s : L ⟶ Spec (CommRingCat.of F))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (R : SpaceRep p ((_root_.HodgeAtoms.schemeStackMap s).vcomp r)) :
    Nonempty (SpaceRep p r) := by
  classical
  let B : Scheme.{u} := Spec (CommRingCat.of F)
  let rL : StackInGroupoids.Hom (schemeStack L) X :=
    (_root_.HodgeAtoms.schemeStackMap s).vcomp r
  let D : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (p.app ⟨b⟩).toFunctor (r.app ⟨b⟩).toFunctor
  let M : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → (D b ⥤ D b') :=
    fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p r v
  -- Step 0: `s : L ⟶ Spec F` is flat, surjective, and quasi-compact (hence fpqc).
  obtain ⟨K, hK, ⟨eL⟩⟩ := hL
  let _ : Field K := hK.toField
  have : IsAffine L := IsAffine.of_isIso eL.hom
  have : QuasiCompact s := inferInstance
  have : Flat s := by
    have hφ : Flat (Spec.map ((Scheme.ΓSpecIso (.of F)).inv ≫ s.appTop)) := by
      rw [Flat.SpecMap_iff]
      let _ : Algebra F Γ(L, ⊤) := ((Scheme.ΓSpecIso (.of F)).inv ≫ s.appTop).hom.toAlgebra
      exact Module.Flat.of_free
    have hfac : s = L.isoSpec.hom ≫ Spec.map ((Scheme.ΓSpecIso (.of F)).inv ≫ s.appTop) ≫
        Spec.map (Scheme.ΓSpecIso (.of F)).hom ≫ B.isoSpec.inv := by
      rw [← Spec.map_comp_assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
        Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfac]; infer_instance
  have : Surjective s := by
    refine ⟨fun y => ?_⟩
    let l₀ : L := eL.inv (Classical.arbitrary (PrimeSpectrum K))
    exact ⟨l₀, Subsingleton.elim (s l₀) y⟩
  -- Step 1: Thinness of the fibres `D b` via fpqc `EffectiveEpi` and representable diagonal of `S`.
  have hThin : ∀ b : Scheme.{u}ᵒᵖ, ∀ (c d : D b), Subsingleton (c ⟶ d) := by
    intro b c d
    refine ⟨fun α β => ?_⟩
    let T : Scheme.{u} := b.unop
    have hsnd : α.snd = β.snd := Discrete.hom_eq
    have hcd_snd : c.snd = d.snd := by
      apply ULift.ext; apply Discrete.ext; exact Discrete.eq_of_hom α.snd
    let w : T ⟶ B := c.snd.down.as
    let TL : Scheme.{u} := pullback w s
    let π : TL ⟶ T := pullback.fst w s
    let qL : TL ⟶ L := pullback.snd w s
    have : Flat π := inferInstance
    have : Surjective π := inferInstance
    have : QuasiCompact π := inferInstance
    have : EffectiveEpi π := inferInstance
    -- Pull `α, β` back to `TL` and compare using `R.subsingleton_hom`.
    have hpull_eq : (S.toSchPseudofunctor.map π.op.toLoc).toFunctor.map α.fst =
        (S.toSchPseudofunctor.map π.op.toLoc).toFunctor.map β.fst := by
      let c₀ := (M π.op).obj c
      let d₀ := (M π.op).obj d
      let α₀ : c₀ ⟶ d₀ := (M π.op).map α
      let β₀ : c₀ ⟶ d₀ := (M π.op).map β
      let wL : (schemeStack L).toSchPseudofunctor.obj ⟨op TL⟩ := ⟨⟨qL⟩⟩
      have hc₀_snd : c₀.snd = ((_root_.HodgeAtoms.schemeStackMap s).app ⟨op TL⟩).toFunctor.obj wL := by
        apply ULift.ext; apply Discrete.ext
        exact pullback.condition (f := w) (g := s)
      have hd₀_snd : d₀.snd = ((_root_.HodgeAtoms.schemeStackMap s).app ⟨op TL⟩).toFunctor.obj wL := by
        have hmapc : c₀.snd = ((schemeStack B).toSchPseudofunctor.map π.op.toLoc).toFunctor.obj c.snd :=
          TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} p r π.op.toLoc c
        have hmapd : d₀.snd = ((schemeStack B).toSchPseudofunctor.map π.op.toLoc).toFunctor.obj d.snd :=
          TauCeti.Stack.twoFiberProduct.map_obj_snd'.{u + 1, u} p r π.op.toLoc d
        rw [hmapd, ← hcd_snd, ← hmapc]; exact hc₀_snd
      have hcw : (rL.app ⟨op TL⟩).toFunctor.obj wL = (r.app ⟨op TL⟩).toFunctor.obj c₀.snd := by
        change (r.app ⟨op TL⟩).toFunctor.obj
          (((_root_.HodgeAtoms.schemeStackMap s).app ⟨op TL⟩).toFunctor.obj wL) = _
        exact congrArg ((r.app ⟨op TL⟩).toFunctor.obj) hc₀_snd.symm
      have hdw : (rL.app ⟨op TL⟩).toFunctor.obj wL = (r.app ⟨op TL⟩).toFunctor.obj d₀.snd := by
        change (r.app ⟨op TL⟩).toFunctor.obj
          (((_root_.HodgeAtoms.schemeStackMap s).app ⟨op TL⟩).toFunctor.obj wL) = _
        exact congrArg ((r.app ⟨op TL⟩).toFunctor.obj) hd₀_snd.symm
      let DL := CategoricalPullback (p.app ⟨op TL⟩).toFunctor (rL.app ⟨op TL⟩).toFunctor
      let cL : DL := ⟨c₀.fst, wL, c₀.iso ≪≫ eqToIso hcw.symm⟩
      let dL : DL := ⟨d₀.fst, wL, d₀.iso ≪≫ eqToIso hdw.symm⟩
      let lift (θ : c₀ ⟶ d₀) : cL ⟶ dL := ⟨θ.fst, 𝟙 wL, by
        have hbase : c₀.snd = d₀.snd := hc₀_snd.trans hd₀_snd.symm
        have hθsnd : θ.snd = eqToHom hbase := Discrete.hom_eq
        have hθw := θ.w
        rw [hθsnd] at hθw
        dsimp [cL, dL]
        calc (p.app ⟨op TL⟩).toFunctor.map θ.fst ≫ (d₀.iso.hom ≫ eqToHom hdw.symm)
            = ((p.app ⟨op TL⟩).toFunctor.map θ.fst ≫ d₀.iso.hom) ≫ eqToHom hdw.symm := by
              simp [Category.assoc]
          _ = (c₀.iso.hom ≫ (r.app ⟨op TL⟩).toFunctor.map (eqToHom hbase)) ≫ eqToHom hdw.symm := by
              rw [hθw]
          _ = c₀.iso.hom ≫ eqToHom hcw.symm := by
              simp [Category.assoc, CategoryTheory.eqToHom_map]
          _ = (c₀.iso.hom ≫ eqToHom hcw.symm) ≫ (rL.app ⟨op TL⟩).toFunctor.map (𝟙 wL) := by
              simp⟩
      have hL_eq : lift α₀ = lift β₀ := (R.subsingleton_hom (op TL) cL dL).allEq _ _
      exact congrArg (fun (γ : cL ⟶ dL) => γ.fst) hL_eq
    -- Descend `α.fst = β.fst` along the fpqc effective epi `π : TL ⟶ T` using `hS.diagonal`.
    let a_c : StackInGroupoids.Hom (schemeStack T) S :=
      (StackInGroupoids.yonedaEquiv T S).inverse.obj c.fst
    let a_d : StackInGroupoids.Hom (schemeStack T) S :=
      (StackInGroupoids.yonedaEquiv T S).inverse.obj d.fst
    obtain ⟨R_cd, _⟩ := (hS.diagonal T a_c).2.2 T a_d
    have : IsIso α.fst := (S.isGroupoid T).all_isIso α.fst
    have : IsIso β.fst := (S.isGroupoid T).all_isIso β.fst
    have h_ac_id : (a_c.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ =
        (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj c.fst :=
      yonedaEquiv_inverse_obj T T S c.fst (𝟙 T)
    have h_ad_id : (a_d.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ =
        (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj d.fst :=
      yonedaEquiv_inverse_obj T T S d.fst (𝟙 T)
    let mkObj (φ : c.fst ⟶ d.fst) [IsIso φ] :
        CategoricalPullback (a_c.app ⟨op T⟩).toFunctor (a_d.app ⟨op T⟩).toFunctor :=
      ⟨⟨⟨𝟙 T⟩⟩, ⟨⟨𝟙 T⟩⟩,
        eqToIso h_ac_id ≪≫
          (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.mapIso (asIso φ) ≪≫
          eqToIso h_ad_id.symm⟩
    let o_α := mkObj α.fst
    let o_β := mkObj β.fst
    let x_α : R_cd.space.obj (op T) := R_cd.pointOf o_α
    let x_β : R_cd.space.obj (op T) := R_cd.pointOf o_β
    have hx_pull : R_cd.space.map π.op x_α = R_cd.space.map π.op x_β := by
      rw [← R_cd.pointOf_restrict π.op o_α, ← R_cd.pointOf_restrict π.op o_β, R_cd.pointOf_eq_iff]
      have h_id_pull : (S.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
            ((S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map α.fst) =
          (S.toSchPseudofunctor.map π.op.toLoc).toFunctor.map
            ((S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map β.fst) := by
        have hnat : ∀ (φ : c.fst ⟶ d.fst),
            (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map φ =
              (S.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app c.fst ≫ φ ≫
                (S.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app d.fst := fun φ => by
          have h := (S.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.naturality φ
          have h1 : (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map φ =
              ((S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map φ ≫
                (S.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app d.fst) ≫
                (S.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app d.fst := by
            erw [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
          have h2 : (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map φ ≫
              (S.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app d.fst =
              (S.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app c.fst ≫ φ := h
          rw [h1, h2]; erw [Category.assoc]; rfl
        rw [hnat α.fst, hnat β.fst]
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hpull_eq]
      have h_iso_eq : (S.toSchPseudofunctor.map π.op.toLoc).toFunctor.map o_α.iso.hom =
          (S.toSchPseudofunctor.map π.op.toLoc).toFunctor.map o_β.iso.hom := by
        dsimp only [o_α, o_β, mkObj]
        simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, CategoryTheory.Functor.map_comp, h_id_pull]
      refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
      change (a_c.app ⟨op TL⟩).toFunctor.map (𝟙 _) ≫
          ((a_c.naturality π.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 T⟩⟩ ≫
            (S.toSchPseudofunctor.map π.op.toLoc).toFunctor.map o_β.iso.hom ≫
            (a_d.naturality π.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T⟩⟩) =
        ((a_c.naturality π.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 T⟩⟩ ≫
          (S.toSchPseudofunctor.map π.op.toLoc).toFunctor.map o_α.iso.hom ≫
          (a_d.naturality π.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 T⟩⟩) ≫
        (a_d.app ⟨op TL⟩).toFunctor.map (𝟙 _)
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id, h_iso_eq]
    let g_α : yoneda.obj T ⟶ R_cd.space := yonedaEquiv.symm x_α
    let g_β : yoneda.obj T ⟶ R_cd.space := yonedaEquiv.symm x_β
    have hg_pull : yoneda.map π ≫ g_α = yoneda.map π ≫ g_β := by
      apply yonedaEquiv.injective
      rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hx_pull
    have hdiag_mono := R_cd.isAlgebraicSpace.representableDiagonal.monomorphisms_diag
    let pair : yoneda.obj T ⟶ R_cd.space ⨯ R_cd.space := prod.lift g_α g_β
    let E_eq : Scheme.{u} := hdiag_mono.rep.pullback pair
    let p₁_eq : yoneda.obj E_eq ⟶ R_cd.space := hdiag_mono.rep.fst pair
    let m_eq : E_eq ⟶ T := hdiag_mono.rep.snd pair
    have hm_mono : Mono m_eq := hdiag_mono.property_snd pair
    have hpb_eq : IsPullback p₁_eq (yoneda.map m_eq) (diag R_cd.space) pair :=
      hdiag_mono.rep.isPullback pair
    have hfac_cond : (yoneda.map π ≫ g_α) ≫ diag R_cd.space = yoneda.map π ≫ pair := by
      apply prod.hom_ext
      · simp [pair]
      · simp [pair, hg_pull]
    let lift_π : TL ⟶ E_eq := yoneda.preimage (hpb_eq.lift (yoneda.map π ≫ g_α) (yoneda.map π) hfac_cond)
    have hlift_π : lift_π ≫ m_eq = π := yoneda.map_injective (by
      rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, hpb_eq.lift_snd])
    have hdesc_cond : ∀ {Z : Scheme.{u}} (u₁ u₂ : Z ⟶ TL), u₁ ≫ π = u₂ ≫ π →
        u₁ ≫ lift_π = u₂ ≫ lift_π := fun {Z} u₁ u₂ hu =>
      (cancel_mono m_eq).1 (by rw [Category.assoc, Category.assoc, hlift_π, hu])
    let σ : T ⟶ E_eq := EffectiveEpi.desc π lift_π hdesc_cond
    have hσ_fac : π ≫ σ = lift_π := EffectiveEpi.fac π lift_π hdesc_cond
    have hσ_sec : σ ≫ m_eq = 𝟙 T := (cancel_epi π).1 (by
      rw [← Category.assoc, hσ_fac, hlift_π, Category.comp_id])
    have hg_eq : g_α = g_β := by
      have hm_eq : yoneda.map m_eq ≫ g_α = yoneda.map m_eq ≫ g_β := by
        have h1 := congrArg (· ≫ prod.fst) hpb_eq.w
        have h2 := congrArg (· ≫ prod.snd) hpb_eq.w
        dsimp only [diag, pair] at h1 h2
        simp only [Category.assoc, prod.lift_fst, prod.lift_snd, Category.comp_id] at h1 h2
        exact h1.symm.trans h2
      calc g_α = yoneda.map (𝟙 T) ≫ g_α := by simp
        _ = yoneda.map (σ ≫ m_eq) ≫ g_α := by rw [hσ_sec]
        _ = yoneda.map σ ≫ yoneda.map m_eq ≫ g_α := by rw [CategoryTheory.Functor.map_comp, Category.assoc]
        _ = yoneda.map σ ≫ yoneda.map m_eq ≫ g_β := by rw [hm_eq]
        _ = yoneda.map (σ ≫ m_eq) ≫ g_β := by rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
        _ = g_β := by rw [hσ_sec]; simp
    have hx_eq : x_α = x_β := by
      have := congrArg yonedaEquiv hg_eq
      simpa [g_α, g_β] using this
    obtain ⟨eo⟩ := R_cd.pointOf_eq_iff.1 hx_eq
    have heofst : eo.hom.fst = 𝟙 (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) :=
      Discrete.hom_eq
    have heosnd : eo.hom.snd = 𝟙 (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) :=
      Discrete.hom_eq
    have hiso_eq : o_α.iso.hom = o_β.iso.hom := by
      have hw := eo.hom.w
      rw [heofst, heosnd] at hw
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id] at hw
      exact hw.symm
    have hmap_id_eq : (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map α.fst =
        (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map β.fst := by
      dsimp only [o_α, o_β, mkObj] at hiso_eq
      simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom] at hiso_eq
      exact (cancel_epi (eqToIso h_ac_id).hom).1 ((cancel_mono (eqToIso h_ad_id.symm).hom).1
        (by simpa only [Category.assoc] using hiso_eq))
    have hfst : α.fst = β.fst := by
      have hnat : ∀ (φ : c.fst ⟶ d.fst),
          φ = (S.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app c.fst ≫
              (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map φ ≫
              (S.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app d.fst := fun φ => by
        have h : (S.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.map φ ≫
            (S.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app d.fst =
            (S.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app c.fst ≫ φ :=
          (S.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.naturality φ
        erw [h, ← Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]
      rw [hnat α.fst, hnat β.fst, hmap_id_eq]
    exact CategoricalPullback.hom_ext hfst hsnd
  exact spaceRep_of_thin_algebraic p hS hX r hThin

end

end HodgeAtoms.Stack
