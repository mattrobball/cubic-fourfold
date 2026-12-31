module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Opposite

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- The sections of a pullback of presheaves along a yoneda map can be computed componentwise. -/
private noncomputable def Gpair {B F : SchemePresheaf.{u}}
    (q : F ⟶ B) {W : Scheme.{u}} (r : yoneda.obj W ⟶ B) (T : Scheme.{u}) :
    (pullback q r).obj (op T) ≅
      Types.PullbackObj (q.app (op T)) (r.app (op T)) :=
  (pullbackObjIso q r (op T)).trans (Types.pullbackIsoPullback _ _)

private theorem Gpair_fst_apply {B F : SchemePresheaf.{u}}
    (q : F ⟶ B) {W : Scheme.{u}} (r : yoneda.obj W ⟶ B) (T : Scheme.{u})
    (x : (pullback q r).obj (op T)) :
    ((Gpair q r T).hom x).val.1 = (pullback.fst q r).app (op T) x := by
  rw [Gpair, Iso.trans_hom]
  simp only [comp_apply]
  rw [Types.pullbackIsoPullback_hom_fst]
  simpa only [comp_apply] using congrArg (fun f => f x)
    (pullbackObjIso_hom_comp_fst q r (op T))

private theorem Gpair_snd {B F : SchemePresheaf.{u}}
    (q : F ⟶ B) {W : Scheme.{u}} (r : yoneda.obj W ⟶ B) (T : Scheme.{u})
    (x : (pullback q r).obj (op T)) :
    ((Gpair q r T).hom x).val.2 = (pullback.snd q r).app (op T) x := by
  rw [Gpair, Iso.trans_hom]
  simp only [comp_apply]
  rw [Types.pullbackIsoPullback_hom_snd]
  simpa only [comp_apply] using congrArg (fun f => f x)
    (pullbackObjIso_hom_comp_snd q r (op T))

/-- Two sections of a pullback presheaf are equal if both components are equal. -/
private theorem Gpair_inj {B F : SchemePresheaf.{u}}
    (q : F ⟶ B) {W : Scheme.{u}} (r : yoneda.obj W ⟶ B) (T : Scheme.{u})
    (x y : (pullback q r).obj (op T))
    (h1 : (pullback.fst q r).app (op T) x = (pullback.fst q r).app (op T) y)
    (h2 : (pullback.snd q r).app (op T) x = (pullback.snd q r).app (op T) y) :
    x = y := by
  have h1' : ((Gpair q r T).hom x).val.1 = ((Gpair q r T).hom y).val.1 := by
    rw [Gpair_fst_apply, Gpair_fst_apply, h1]
  have h2' : ((Gpair q r T).hom x).val.2 = ((Gpair q r T).hom y).val.2 := by
    rw [Gpair_snd, Gpair_snd, h2]
  have h3 : (Gpair q r T).hom x = (Gpair q r T).hom y := by
    apply Subtype.ext
    apply Prod.ext_iff.mpr
    exact ⟨h1', h2'⟩
  have e2 : ∀ z, (Gpair q r T).inv ((Gpair q r T).hom z) = z := fun z => by
    rw [← comp_apply, Iso.hom_inv_id, id_apply]
  calc x = (Gpair q r T).inv ((Gpair q r T).hom x) := (e2 x).symm
    _ = (Gpair q r T).inv ((Gpair q r T).hom y) := congrArg _ h3
    _ = y := e2 y

/-- The section of a pullback presheaf determined by a compatible pair. -/
private noncomputable def Gmk {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (q : F ⟶ yoneda.obj E) {W : Scheme.{u}} (s : W ⟶ E) (T : Scheme.{u}) :
    Types.PullbackObj (q.app (op T)) ((yoneda.map s).app (op T)) →
      (pullback q (yoneda.map s)).obj (op T) :=
  fun p => (Gpair q (yoneda.map s) T).inv p

private theorem Gmk_fst {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (q : F ⟶ yoneda.obj E) {W : Scheme.{u}} (s : W ⟶ E) (T : Scheme.{u})
    (p : Types.PullbackObj (q.app (op T)) ((yoneda.map s).app (op T))) :
    (pullback.fst q (yoneda.map s)).app (op T) (Gmk q s T p) = p.val.1 := by
  have h := Gpair_fst_apply q (yoneda.map s) T (Gmk q s T p)
  have h2 : (Gpair q (yoneda.map s) T).hom (Gmk q s T p) = p := by
    rw [Gmk, ← comp_apply, Iso.inv_hom_id, id_apply]
  rw [h2] at h
  exact h.symm

private theorem Gmk_snd {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (q : F ⟶ yoneda.obj E) {W : Scheme.{u}} (s : W ⟶ E) (T : Scheme.{u})
    (p : Types.PullbackObj (q.app (op T)) ((yoneda.map s).app (op T))) :
    (pullback.snd q (yoneda.map s)).app (op T) (Gmk q s T p) = p.val.2 := by
  have h := Gpair_snd q (yoneda.map s) T (Gmk q s T p)
  have h2 : (Gpair q (yoneda.map s) T).hom (Gmk q s T p) = p := by
    rw [Gmk, ← comp_apply, Iso.inv_hom_id, id_apply]
  rw [h2] at h
  exact h.symm

/-- A pullback of an algebraic space and a representable presheaf is an fppf sheaf. -/
private theorem GSheaf {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E) {W : Scheme.{u}} (s : W ⟶ E) :
    Presheaf.IsSheaf Scheme.fppfTopology (pullback q (yoneda.map s)) := by
  have hlim : ∀ j : WalkingCospan,
      Presheaf.IsSheaf Scheme.fppfTopology ((cospan q (yoneda.map s)).obj j) := by
    intro j
    match j with
    | WalkingCospan.left => exact hF.isSheaf
    | WalkingCospan.right =>
      exact (isSheaf_iff_isSheaf_of_type _ (yoneda.obj W)).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
    | WalkingCospan.one =>
      exact (isSheaf_iff_isSheaf_of_type _ (yoneda.obj E)).2
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  exact ObjectProperty.prop_limit (Presheaf.IsSheaf Scheme.fppfTopology) (cospan q (yoneda.map s)) hlim

/-- A sheaf for the fppf topology is separated for a singleton covering arrow. -/
private theorem separatedFor_singleton_of_isSheaf {X T : Scheme.{u}} {P : SchemePresheaf.{u}}
    (hP : Presheaf.IsSheaf Scheme.fppfTopology P) (π : X ⟶ T)
    [Flat π] [Surjective π] [LocallyOfFinitePresentation π] :
    Function.Injective (P.map π.op) := by
  have hP' : Presieve.IsSheaf Scheme.fppfTopology P :=
    (isSheaf_iff_isSheaf_of_type _ P).1 hP
  have hr : Sieve.generate (Presieve.singleton π) ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck π.singleton_mem_fppfPrecoverage
  have hsep : Presieve.IsSeparatedFor P (Sieve.generate (Presieve.singleton π)).arrows :=
    hP'.isSeparated _ hr
  have hsep' : Presieve.IsSeparatedFor P (Presieve.singleton π) :=
    Presieve.isSeparatedFor_iff_generate.mpr hsep
  exact Presieve.isSeparatedFor_singleton.mp hsep'

/-- A sheaf for the fppf topology amalgamates compatible families over a singleton cover. -/
private theorem amalgamation_singleton_of_isSheaf {X T : Scheme.{u}} {P : SchemePresheaf.{u}}
    (hP : Presheaf.IsSheaf Scheme.fppfTopology P) (π : X ⟶ T)
    [Flat π] [Surjective π] [LocallyOfFinitePresentation π]
    (a : P.obj (op X))
    (h : ∀ {Y : Scheme.{u}} (p₁ p₂ : Y ⟶ X), p₁ ≫ π = p₂ ≫ π →
      P.map p₁.op a = P.map p₂.op a) :
    ∃ b, P.map π.op b = a := by
  have hP' : Presieve.IsSheaf Scheme.fppfTopology P :=
    (isSheaf_iff_isSheaf_of_type _ P).1 hP
  have hr : Sieve.generate (Presieve.singleton π) ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck π.singleton_mem_fppfPrecoverage
  have hfor : Presieve.IsSheafFor P (Presieve.singleton π) :=
    hP'.isSheafFor _ hr
  have hfor' := (Presieve.isSheafFor_singleton.mp hfor) a (fun {Y} p₁ p₂ h' => h p₁ p₂ h')
  exact ⟨hfor'.choose, hfor'.choose_spec.1⟩

/-- A representative over an affine open is identified with the pullback when its map agrees with
the descent datum induced by the algebraic space. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_descends_affine_etale.representable.identify_descended_scheme"]
theorem finite_scheme_descends_affine_etale_representable_identify_descended_scheme
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (U : E.Opens) (hU : IsAffineOpen U)
    (V : Scheme.{u}) (v : V ⟶ U)
    (hV : IsAffine V) (hv : Etale v) (hvsurj : Surjective v)
    (Z : Scheme.{u}) (f : Z ⟶ V)
    (iso : yoneda.obj Z ≅ pullback q
      (yoneda.map (v ≫ Scheme.Opens.ι U)))
    (hZ : IsAffine Z)
    (hcompat : iso.hom ≫ pullback.snd q
      (yoneda.map (v ≫ Scheme.Opens.ι U)) = yoneda.map f)
    (Z' : Scheme.{u}) (f' : Z' ⟶ U) (g : Z ⟶ Z')
    (hZ' : IsAffine Z') (hpb : IsPullback f g v f')
    (phi : yoneda.obj Z' ⟶ pullback q (yoneda.map (Scheme.Opens.ι U)))
    (hphi : phi ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f')
    (hcompatF : iso.hom ≫ pullback.fst q
      (yoneda.map (v ≫ Scheme.Opens.ι U)) =
        yoneda.map g ≫ phi ≫ pullback.fst q (yoneda.map (Scheme.Opens.ι U)))
    (hcompatU : iso.hom ≫ pullback.snd q
      (yoneda.map (v ≫ Scheme.Opens.ι U)) ≫ yoneda.map v =
        yoneda.map g ≫ phi ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U))) :
    IsIso phi := by
  -- acknowledge hypotheses not needed for this step
  have _ := hU
  have _ := hV
  have _ := hZ
  have _ := hZ'
  have _ := hcompatU
  have hvEtale := hv
  have hvsurj' := hvsurj
  have yoneda_app {X Y : Scheme.{u}} (f : X ⟶ Y) (P : Scheme.{u}) (h : P ⟶ X) :
      (yoneda.map f).app (op P) h = h ≫ f := rfl
  have yoneda_obj_map {Y T P : Scheme.{u}} (π : P ⟶ T) (h : T ⟶ Y) :
      (yoneda.obj Y).map π.op h = π ≫ h := rfl
  have hGsheaf : Presheaf.IsSheaf Scheme.fppfTopology
      (pullback q (yoneda.map (Scheme.Opens.ι U))) := GSheaf hF q (Scheme.Opens.ι U)
  have hZY : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj Z') :=
    (isSheaf_iff_isSheaf_of_type _ (yoneda.obj Z')).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  -- component of `phi` over the base
  have hphiU : ∀ {T : Scheme.{u}} (b : T ⟶ Z'),
      (pullback.snd q (yoneda.map (Scheme.Opens.ι U))).app (op T) ((phi.app (op T)) b) = b ≫ f' := by
    intro T b
    have h1 := congrArg (fun n => n.app (op T)) hphi
    rw [NatTrans.comp_app] at h1
    have h2 := congrArg (fun f => f b) h1
    rw [comp_apply, yoneda_app] at h2
    exact h2
  -- component of `iso.hom` over the base
  have hcompat_v : ∀ {P : Scheme.{u}} (z : P ⟶ Z),
      (pullback.snd q (yoneda.map (v ≫ Scheme.Opens.ι U))).app (op P)
        ((iso.hom.app (op P)) z) = z ≫ f := by
    intro P z
    have h1 := congrArg (fun n => n.app (op P)) hcompat
    rw [NatTrans.comp_app] at h1
    have h2 := congrArg (fun f => f z) h1
    rw [comp_apply, yoneda_app] at h2
    exact h2
  have hcompat_F : ∀ {P : Scheme.{u}} (z : P ⟶ Z),
      (pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))).app (op P)
        ((iso.hom.app (op P)) z) =
        (pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op P)
          ((phi.app (op P)) (z ≫ g)) := by
    intro P z
    have h1 := congrArg (fun n => n.app (op P)) hcompatF
    rw [NatTrans.comp_app] at h1
    have h2 := congrArg (fun f => f z) h1
    simp only [comp_apply] at h2
    exact h2
  have e_linv : ∀ {P : Scheme.{u}} (z : P ⟶ Z),
      iso.inv.app (op P) ((iso.hom.app (op P)) z) = z := by
    intro P z
    have h1 := congrArg (fun n => n.app (op P)) (Iso.hom_inv_id iso)
    rw [NatTrans.comp_app] at h1
    have h2 := congrArg (fun f => f z) h1
    simp only [comp_apply] at h2
    exact h2
  have e_rinv : ∀ {P : Scheme.{u}}
      (w : (pullback q (yoneda.map (v ≫ Scheme.Opens.ι U))).obj (op P)),
      iso.hom.app (op P) ((iso.inv.app (op P)) w) = w := by
    intro P w
    have h1 := congrArg (fun n => n.app (op P)) (Iso.inv_hom_id iso)
    rw [NatTrans.comp_app] at h1
    have h2 := congrArg (fun f => f w) h1
    simp only [comp_apply] at h2
    exact h2
  have phi_nat {T P : Scheme.{u}} (π : P ⟶ T) (b : T ⟶ Z') :
      phi.app (op P) (π ≫ b) =
        (pullback q (yoneda.map (Scheme.Opens.ι U))).map π.op ((phi.app (op T)) b) := by
    have h1 := congrArg (fun f => f b) (phi.naturality π.op)
    simp only [comp_apply] at h1
    exact h1
  have hA_nat {T P : Scheme.{u}} (π : P ⟶ T)
      (x : (pullback q (yoneda.map (Scheme.Opens.ι U))).obj (op T)) :
      (pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op P)
          (((pullback q (yoneda.map (Scheme.Opens.ι U))).map π.op) x) =
        F.map π.op (((pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op T)) x) := by
    have h1 := congrArg (fun f => f x)
      ((pullback.fst q (yoneda.map (Scheme.Opens.ι U))).naturality π.op)
    simp only [comp_apply] at h1
    exact h1
  have hS_nat {T P : Scheme.{u}} (π : P ⟶ T)
      (x : (pullback q (yoneda.map (Scheme.Opens.ι U))).obj (op T)) :
      (pullback.snd q (yoneda.map (Scheme.Opens.ι U))).app (op P)
          (((pullback q (yoneda.map (Scheme.Opens.ι U))).map π.op) x) =
        π ≫ (pullback.snd q (yoneda.map (Scheme.Opens.ι U))).app (op T) x := by
    have h1 := congrArg (fun f => f x)
      ((pullback.snd q (yoneda.map (Scheme.Opens.ι U))).naturality π.op)
    simp only [comp_apply] at h1
    exact h1
  have hq_nat {T P : Scheme.{u}} (π : P ⟶ T) (m : F.obj (op T)) :
      q.app (op P) ((F.map π.op) m) = π ≫ q.app (op T) m := by
    have h1 := congrArg (fun f => f m) (q.naturality π.op)
    simp only [comp_apply] at h1
    exact h1
  have hcompatX : ∀ {T : Scheme.{u}} (x : (pullback q (yoneda.map (Scheme.Opens.ι U))).obj (op T)),
      q.app (op T) ((pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op T) x) =
        (pullback.snd q (yoneda.map (Scheme.Opens.ι U))).app (op T) x ≫ Scheme.Opens.ι U := by
    intro T x
    have h := ((Gpair q (yoneda.map (Scheme.Opens.ι U)) T).hom x).property
    rw [Gpair_fst_apply, Gpair_snd] at h
    exact h
  -- injectivity of `phi` at every stage
  have hphi_inj : ∀ T : Scheme.{u}, Function.Injective (phi.app (op T)) := by
    intro T b₁ b₂ hbb
    set c := b₁ ≫ f' with hc
    set Yc := pullback v c with hYc
    set Q₁ := pullback.fst v c with hQ₁
    set Q₂ := pullback.snd v c with hQ₂
    have hf' : b₁ ≫ f' = b₂ ≫ f' := by rw [← hphiU b₁, hbb, hphiU b₂]
    have hEtAlong : MorphismProperty.IsStableUnderBaseChangeAlong
        (@AlgebraicGeometry.Etale) c :=
      @MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange
        _ _ (@AlgebraicGeometry.Etale) inferInstance _ _ c
    have hEtQ : Etale Q₂ := MorphismProperty.pullback_snd v c hv
    have hSurjQ : Surjective Q₂ := inferInstance
    have hFlatQ : Flat Q₂ := inferInstance
    have hLfpQ : LocallyOfFinitePresentation Q₂ := inferInstance
    have hpY : IsPullback Q₁ Q₂ v c := IsPullback.of_hasPullback v c
    have hcond : Q₁ ≫ v = Q₂ ≫ c := pullback.condition
    have hw1 : Q₁ ≫ v = (Q₂ ≫ b₁) ≫ f' := by
      rw [hcond]
      show Q₂ ≫ (b₁ ≫ f') = (Q₂ ≫ b₁) ≫ f'
      exact (Category.assoc _ _ _).symm
    have hw2 : Q₁ ≫ v = (Q₂ ≫ b₂) ≫ f' := by
      rw [hcond]
      show Q₂ ≫ (b₁ ≫ f') = (Q₂ ≫ b₂) ≫ f'
      rw [hf', Category.assoc]
    set z₁ := hpb.lift Q₁ (Q₂ ≫ b₁) hw1 with hz₁
    set z₂ := hpb.lift Q₁ (Q₂ ≫ b₂) hw2 with hz₂
    have hz₁f : z₁ ≫ f = Q₁ := hpb.lift_fst _ _ hw1
    have hz₂f : z₂ ≫ f = Q₁ := hpb.lift_fst _ _ hw2
    have hz₁g : z₁ ≫ g = Q₂ ≫ b₁ := hpb.lift_snd _ _ hw1
    have hz₂g : z₂ ≫ g = Q₂ ≫ b₂ := hpb.lift_snd _ _ hw2
    have hSV1 : (pullback.snd q (yoneda.map (v ≫ Scheme.Opens.ι U))).app (op Yc)
        ((iso.hom.app (op Yc)) z₁) = Q₁ := by
      rw [hcompat_v z₁, hz₁f]
    have hSV2 : (pullback.snd q (yoneda.map (v ≫ Scheme.Opens.ι U))).app (op Yc)
        ((iso.hom.app (op Yc)) z₂) = Q₁ := by
      rw [hcompat_v z₂, hz₂f]
    have hA : (pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))).app (op Yc)
          ((iso.hom.app (op Yc)) z₁) =
        (pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))).app (op Yc)
          ((iso.hom.app (op Yc)) z₂) := by
      rw [hcompat_F z₁, hcompat_F z₂, hz₁g, hz₂g]
      simp only [phi_nat Q₂ b₁, phi_nat Q₂ b₂, hbb]
    have hpair : iso.hom.app (op Yc) z₁ = iso.hom.app (op Yc) z₂ :=
      Gpair_inj q (yoneda.map (v ≫ Scheme.Opens.ι U)) Yc
        (iso.hom.app (op Yc) z₁) (iso.hom.app (op Yc) z₂) hA (hSV1.trans hSV2.symm)
    have hz12 : z₁ = z₂ := by
      calc z₁ = iso.inv.app (op Yc) ((iso.hom.app (op Yc)) z₁) := (e_linv z₁).symm
        _ = iso.inv.app (op Yc) ((iso.hom.app (op Yc)) z₂) := congrArg _ hpair
        _ = z₂ := e_linv z₂
    have hb : Q₂ ≫ b₁ = Q₂ ≫ b₂ := by rw [← hz₁g, ← hz₂g, hz12]
    exact separatedFor_singleton_of_isSheaf hZY Q₂ hb
  -- surjectivity of `phi` at every stage
  have hphi_surj : ∀ T : Scheme.{u}, Function.Surjective (phi.app (op T)) := by
    intro T x
    set s := (pullback.snd q (yoneda.map (Scheme.Opens.ι U))).app (op T) x with hs
    set P := pullback v s with hP
    set π := pullback.snd v s with hπ
    set p₁ := pullback.fst v s with hp₁
    have hEtAlongP : MorphismProperty.IsStableUnderBaseChangeAlong
        (@AlgebraicGeometry.Etale) s :=
      @MorphismProperty.instIsStableUnderBaseChangeAlongOfIsStableUnderBaseChange
        _ _ (@AlgebraicGeometry.Etale) inferInstance _ _ s
    have hEtP : Etale π := MorphismProperty.pullback_snd v s hvEtale
    have hSurjP : Surjective π := inferInstance
    have hFlatP : Flat π := inferInstance
    have hLfpP : LocallyOfFinitePresentation π := inferInstance
    have hcond : p₁ ≫ v = π ≫ s := pullback.condition
    set x' := (pullback q (yoneda.map (Scheme.Opens.ι U))).map π.op x with hx'
    have hx'A : (pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op P) x' =
        F.map π.op ((pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op T) x) := hA_nat π x
    have hx'S : (pullback.snd q (yoneda.map (Scheme.Opens.ι U))).app (op P) x' = π ≫ s := by
      rw [hx', hS_nat π x]
    have hwF : q.app (op P) ((pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op P) x') =
        p₁ ≫ (v ≫ Scheme.Opens.ι U) := by
      rw [hx'A, hq_nat π, hcompatX x]
      show π ≫ (s ≫ Scheme.Opens.ι U) = p₁ ≫ (v ≫ Scheme.Opens.ι U)
      rw [← Category.assoc, ← hcond, Category.assoc]
    set w : Types.PullbackObj (q.app (op P))
        ((yoneda.map (v ≫ Scheme.Opens.ι U)).app (op P)) :=
      ⟨⟨(pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op P) x', p₁⟩, hwF⟩ with hw
    set w₀ := Gmk q (v ≫ Scheme.Opens.ι U) P w with hwdef
    have hw₀F : (pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))).app (op P) w₀ =
        (pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op P) x' :=
      Gmk_fst q (v ≫ Scheme.Opens.ι U) P w
    have hw₀V : (pullback.snd q (yoneda.map (v ≫ Scheme.Opens.ι U))).app (op P) w₀ = p₁ :=
      Gmk_snd q (v ≫ Scheme.Opens.ι U) P w
    set z := iso.inv.app (op P) w₀ with hz
    set a := z ≫ g with ha
    have hzf : z ≫ f = p₁ := by
      have h := hcompat_v z
      rw [e_rinv w₀, hw₀V] at h
      exact h.symm
    have hphiA : phi.app (op P) a = x' := by
      apply Gpair_inj q (yoneda.map (Scheme.Opens.ι U)) P
      · have h1 : (pullback.fst q (yoneda.map (Scheme.Opens.ι U))).app (op P)
            (phi.app (op P) a) =
            (pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))).app (op P)
              ((iso.hom.app (op P)) z) := by
          have h3 := congrArg (fun n => n.app (op P)) hcompatF
          rw [NatTrans.comp_app] at h3
          have h4 := congrArg (fun f => f z) h3
          simp only [NatTrans.comp_app, comp_apply, yoneda_app] at h4
          exact h4.symm
        rw [h1, e_rinv w₀, hw₀F]
      · have h2 : (pullback.snd q (yoneda.map (Scheme.Opens.ι U))).app (op P)
            (phi.app (op P) a) = a ≫ f' := hphiU a
        have h3 : a ≫ f' = π ≫ s := by
          rw [ha]
          calc z ≫ g ≫ f' = z ≫ f ≫ v := by rw [← hpb.w]
            _ = p₁ ≫ v := by rw [← Category.assoc, hzf]
            _ = π ≫ s := hcond
        rw [h2, h3, ← hx'S]
    -- descent of `a` along the cover `π`
    set W := pullback π π with hW
    set Q₁ := pullback.fst π π with hQ₁
    set Q₂ := pullback.snd π π with hQ₂
    have hQcond : Q₁ ≫ π = Q₂ ≫ π := pullback.condition
    have hQ₁a : Q₁ ≫ a = Q₂ ≫ a := by
      apply hphi_inj W
      rw [phi_nat Q₁ a, phi_nat Q₂ a, hphiA]
      have h2 : (pullback q (yoneda.map (Scheme.Opens.ι U))).map Q₁.op x' =
          (pullback q (yoneda.map (Scheme.Opens.ι U))).map (Q₁ ≫ π).op x := by
        rw [op_comp, Functor.map_comp, comp_apply]
      have h3 : (pullback q (yoneda.map (Scheme.Opens.ι U))).map Q₂.op x' =
          (pullback q (yoneda.map (Scheme.Opens.ι U))).map (Q₂ ≫ π).op x := by
        rw [op_comp, Functor.map_comp, comp_apply]
      rw [h2, h3, hQcond]
    have hamp : ∀ {Y : Scheme.{u}} (p₁' p₂' : Y ⟶ P),
        p₁' ≫ π = p₂' ≫ π → p₁' ≫ a = p₂' ≫ a := by
      intro Y p₁' p₂' hpp
      set lwp := IsPullback.lift (IsPullback.of_hasPullback π π) p₁' p₂' hpp with hlwp
      have e1 : lwp ≫ Q₁ = p₁' := IsPullback.lift_fst _ _ _ hpp
      have e2 : lwp ≫ Q₂ = p₂' := IsPullback.lift_snd _ _ _ hpp
      rw [← e1, ← e2, Category.assoc, Category.assoc, hQ₁a]
    obtain ⟨b, hb⟩ := amalgamation_singleton_of_isSheaf hZY π a hamp
    have hb' : π ≫ b = a := hb
    refine ⟨b, ?_⟩
    have hsep_eq : (pullback q (yoneda.map (Scheme.Opens.ι U))).map π.op (phi.app (op T) b) =
        (pullback q (yoneda.map (Scheme.Opens.ι U))).map π.op x := by
      have e : phi.app (op P) (π ≫ b) =
          (pullback q (yoneda.map (Scheme.Opens.ι U))).map π.op (phi.app (op T) b) := phi_nat π b
      rw [← e, hb', hphiA, hx']
    exact separatedFor_singleton_of_isSheaf hGsheaf π hsep_eq
  have hTI : ∀ T : Schemeᵒᵖ, IsIso (phi.app T) := fun T =>
    (isIso_iff_bijective _).mpr ⟨hphi_inj T.unop, hphi_surj T.unop⟩
  exact NatIso.isIso_of_isIso_app phi

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
