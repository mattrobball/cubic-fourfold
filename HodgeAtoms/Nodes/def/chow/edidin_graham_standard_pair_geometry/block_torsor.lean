module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.block_map
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.diagonal_action
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.local_sections_torsor
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action.api
import StacksFrontier.AlgebraicGeometry.Cohomology.KunnethLowDegree.DirectImage
import StacksFrontier.AlgebraicGeometry.Spaces.Flat.ImpurityAffineLimitDescentGeneral

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- Global sections that vanish against every member of a generating family are equal. -/
private theorem eq_of_mul_generators {X : Scheme.{u}} {κ : Type u} (s : κ → Γ(X, ⊤))
    (hs : ⨆ j, X.basicOpen (s j) = ⊤) (a b : Γ(X, ⊤)) (h : ∀ j, a * s j = b * s j) : a = b := by
  refine X.sheaf.eq_of_locally_eq' (fun j => X.basicOpen (s j)) ⊤ (fun j => homOfLE le_top)
    hs.ge a b fun j => ?_
  have hu : IsUnit (X.presheaf.map (homOfLE (le_top : X.basicOpen (s j) ≤ ⊤)).op (s j)) :=
    X.toRingedSpace.isUnit_res_basicOpen (s j)
  change X.presheaf.map (homOfLE le_top).op a = X.presheaf.map (homOfLE le_top).op b
  refine hu.mul_left_inj.mp ?_
  rw [← map_mul, ← map_mul, h j]

/-- A diagonal torus action on affine space, with one scaling character for each block of
coordinates, has the locus of nonzero blocks as a torsor over the product of the projective
spaces of the blocks. -/
theorem exists_blockTorsor {K σ κ : Type u} [Field K] [Finite σ] [Finite κ] {d : ℕ}
    (e : ULift.{u} (Fin d) ≃ σ × κ) :
    let T : Over (Spec (CommRingCat.of K)) := (SplitTorus.groupScheme K σ).X
    let V : Over (Spec (CommRingCat.of K)) :=
      Over.mk ((AffineSpace (ULift.{u} (Fin d)) (Spec (CommRingCat.of K))) ↘
        Spec (CommRingCat.of K))
    let A := MvPolynomial.homogeneousSubmodule κ K
    let P : Over (Spec (CommRingCat.of K)) := Over.mk (Proj.toSpecZero A ≫ Spec.map
      (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv κ K).symm.toRingHom))
    let x (k : ULift.{u} (Fin d)) := AffineSpace.coord (Spec (CommRingCat.of K)) k
    ∃ act : ModObj (M := T) V,
      letI := act
      EdidinGrahamLinearAction (Spec (CommRingCat.of K)) T d act ∧
      ∃ Y : QuotientStackObj T V (∏ᶜ fun _ : σ => P),
        IsOpenImmersion Y.eps.left ∧
        (∃ χ : ∀ X : Over (Spec (CommRingCat.of K)), (X ⟶ T) ≃* (σ → Γ(X.left, ⊤)ˣ),
          (∀ (A : Type u) [CommRing A] [Algebra K A]
            (g : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) ⟶ T) (i : σ),
            (χ _ g i).val = (Scheme.ΓSpecIso (CommRingCat.of A)).inv
              (SplitTorus.schemePointsMulEquiv (R := K) (A := A) g i)) ∧
          ∀ (X : Over (Spec (CommRingCat.of K))) (g : X ⟶ T) (v : X ⟶ V) (k),
            (lift g v ≫ γ[T, V]).left.appTop (x k) = (χ X g (e k).1).val * v.left.appTop (x k)) ∧
        (∀ p : AffineSpace (ULift.{u} (Fin d)) (Spec (CommRingCat.of K)),
          p ∈ Set.range Y.eps.left ↔ ∀ i, ∃ j,
            p ∈ (AffineSpace _ (Spec (CommRingCat.of K))).basicOpen (x (e.symm (i, j)))) ∧
        ∀ (X : Over (Spec (CommRingCat.of K))) (w : X ⟶ Y.E) (i : σ),
          (⨆ j, X.left.basicOpen ((w ≫ Y.eps).left.appTop (x (e.symm (i, j)))) = ⊤) ∧
          IsBlockMap (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
            (fun j => (w ≫ Y.eps).left.appTop (x (e.symm (i, j))))
            (w ≫ Y.π ≫ Pi.π (fun _ : σ => P) i).left := by
  intro T V A P x
  obtain ⟨χ, hχnat, hχaff⟩ := exists_splitTorusPoints K σ
  let ψ : ∀ X : Over (Spec (CommRingCat.of K)), (X ⟶ T) →* (ULift.{u} (Fin d) → Γ(X.left, ⊤)) :=
    fun X =>
      { toFun := fun g k => (χ X g (e k).1).val
        map_one' := by
          funext k
          rw [map_one]
          rfl
        map_mul' := fun a b => by
          funext k
          rw [map_mul]
          rfl }
  have hψ : ∀ (X Y : Over (Spec (CommRingCat.of K))) (p : X ⟶ Y) (g : Y ⟶ T) (k),
      ψ X (p ≫ g) k = p.left.appTop (ψ Y g k) := fun X Y p g k =>
    congrArg Units.val (hχnat X Y p g (e k).1)
  obtain ⟨act, hact⟩ := exists_diagonalAction ψ hψ
  letI := act
  refine ⟨act, ?_, ?_⟩
  · refine EdidinGrahamLinearAction.iff_exists_linearMap.mpr fun X g => ?_
    let L : (ULift.{u} (Fin d) → Γ(X.left, ⊤)) →ₗ[Γ(X.left, ⊤)]
        (ULift.{u} (Fin d) → Γ(X.left, ⊤)) :=
      LinearMap.pi fun k => (ψ X g k) • LinearMap.proj k
    refine ⟨L, fun v => ?_⟩
    funext k
    exact (hact X g v k).symm
  -- the open locus of nonzero blocks
  let U : (AffineSpace (ULift.{u} (Fin d)) (Spec (CommRingCat.of K))).Opens :=
    ⟨⋂ i, ⋃ j, ((AffineSpace _ (Spec (CommRingCat.of K))).basicOpen (x (e.symm (i, j))) :
        Set (AffineSpace (ULift.{u} (Fin d)) (Spec (CommRingCat.of K)))),
      isOpen_iInter_of_finite fun _ => isOpen_iUnion fun _ => (Scheme.basicOpen _ _).isOpen⟩
  have hU : ∀ p, p ∈ U ↔ ∀ i, ∃ j,
      p ∈ (AffineSpace _ (Spec (CommRingCat.of K))).basicOpen (x (e.symm (i, j))) := by
    intro p
    change p ∈ (⋂ i, ⋃ j, _) ↔ _
    simp only [Set.mem_iInter, Set.mem_iUnion, SetLike.mem_coe]
  let E : Over (Spec (CommRingCat.of K)) := Over.mk (U.ι ≫ V.hom)
  let eps : E ⟶ V := Over.homMk U.ι rfl
  have hopen : IsOpenImmersion eps.left := inferInstanceAs (IsOpenImmersion U.ι)
  have : Mono eps.left := inferInstanceAs (Mono U.ι)
  have : Mono eps := Over.mono_of_mono_left _
  have hrange : ∀ p, p ∈ Set.range eps.left ↔ ∀ i, ∃ j,
      p ∈ (AffineSpace _ (Spec (CommRingCat.of K))).basicOpen (x (e.symm (i, j))) := by
    intro p
    rw [← hU]
    change p ∈ Set.range U.ι ↔ _
    rw [Scheme.Opens.range_ι]
    rfl
  have hlift : ∀ (X : Over (Spec (CommRingCat.of K))) (v : X ⟶ V),
      (∀ i, ⨆ j, X.left.basicOpen (v.left.appTop (x (e.symm (i, j)))) = ⊤) →
      ∃ w : X ⟶ E, w ≫ eps = v := by
    intro X v hv
    have hsub : Set.range v.left ⊆ Set.range U.ι := by
      rintro _ ⟨p, rfl⟩
      rw [Scheme.Opens.range_ι]
      refine (hU _).mpr fun i => ?_
      have hp : p ∈ ⨆ j, X.left.basicOpen (v.left.appTop (x (e.symm (i, j)))) := by
        rw [hv i]
        trivial
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
      refine ⟨j, ?_⟩
      rw [← Scheme.preimage_basicOpen_top] at hj
      exact hj
    refine ⟨Over.homMk (IsOpenImmersion.lift U.ι v.left hsub) ?_, ?_⟩
    · change IsOpenImmersion.lift U.ι v.left hsub ≫ U.ι ≫ V.hom = X.hom
      rw [IsOpenImmersion.lift_fac_assoc]
      exact Over.w v
    · exact Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hcover : ∀ (X : Over (Spec (CommRingCat.of K))) (w : X ⟶ E) (i : σ),
      ⨆ j, X.left.basicOpen ((w ≫ eps).left.appTop (x (e.symm (i, j)))) = ⊤ := by
    intro X w i
    refine top_le_iff.mp fun p _ => TopologicalSpace.Opens.mem_iSup.mpr ?_
    have hp : (w ≫ eps).left p ∈ Set.range eps.left := ⟨w.left p, rfl⟩
    obtain ⟨j, hj⟩ := (hrange _).mp hp i
    refine ⟨j, ?_⟩
    rw [← Scheme.preimage_basicOpen_top]
    exact hj
  -- the action on the open locus
  have hwhisk : T ◁ eps = lift (fst T E) (snd T E ≫ eps) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd]
  have hactE : ∃ a : T ⊗ E ⟶ E, a ≫ eps = T ◁ eps ≫ γ[T, V] := by
    refine hlift _ _ fun i => ?_
    refine Eq.trans (iSup_congr fun j => ?_) (hcover _ (snd T E) i)
    rw [hwhisk, hact]
    have hu : IsUnit (ψ (T ⊗ E) (fst T E) (e.symm (i, j))) := Units.isUnit _
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hu, top_inf_eq]
  obtain ⟨a, ha⟩ := hactE
  let actE : ModObj (M := T) E :=
    { smul := a
      one_smul := by
        change η[T] ▷ E ≫ a = (λ_ E).hom
        have h1 : η[T] ▷ V ≫ γ[T, V] = (λ_ V).hom := ModObj.one_smul (M := T) V
        rw [← cancel_mono eps, Category.assoc, ha, ← whisker_exchange_assoc, h1,
          leftUnitor_naturality]
      mul_smul := by
        change μ[T] ▷ E ≫ a = (α_ T T E).hom ≫ T ◁ a ≫ a
        have h1 : μ[T] ▷ V ≫ γ[T, V] = (α_ T T V).hom ≫ T ◁ γ[T, V] ≫ γ[T, V] :=
          ModObj.mul_smul (M := T) V
        have h2 : T ◁ a ≫ T ◁ eps = T ◁ (T ◁ eps) ≫ T ◁ γ[T, V] := by
          rw [← whiskerLeft_comp, ha, whiskerLeft_comp]
        rw [← cancel_mono eps, Category.assoc, ha, ← whisker_exchange_assoc, h1, Category.assoc,
          Category.assoc, ha, reassoc_of% h2, associator_naturality_right_assoc] }
  letI := actE
  have hsmul : γ[T, E] ≫ eps = T ◁ eps ≫ γ[T, V] := ha
  have hformE : ∀ (X : Over (Spec (CommRingCat.of K))) (g : X ⟶ T) (v : X ⟶ E) (k),
      ((lift g v ≫ γ[T, E]) ≫ eps).left.appTop (x k) =
        (χ X g (e k).1).val * (v ≫ eps).left.appTop (x k) := by
    intro X g v k
    rw [Category.assoc, hsmul, ← Category.assoc, lift_whiskerLeft]
    exact hact X g (v ≫ eps) k
  -- the block maps to projective space
  have hP : P.hom = Proj.toSpecCoeff A := by
    rw [Proj.toSpecCoeff_def]
    rfl
  let cX (X : Over (Spec (CommRingCat.of K))) : K →+* Γ(X.left, ⊤) :=
    X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  have hexists : ∀ i : σ, ∃ h : E.left ⟶ Proj A,
      IsBlockMap (cX E) (fun j => eps.left.appTop (x (e.symm (i, j)))) h := by
    intro i
    refine exists_isBlockMap (cX E) _ ?_
    have := hcover E (𝟙 E) i
    rwa [Category.id_comp] at this
  choose h hh using hexists
  have hover : ∀ i, h i ≫ P.hom = E.hom := fun i => by
    rw [hP, (hh i).coeff]
    exact Stacks.AlgebraicGeometry.Scheme.toSpecΓ_comp_Spec_map_ΓSpecIso_inv_appTop E.hom
  let πi (i : σ) : E ⟶ P := Over.homMk (h i) (hover i)
  let π : E ⟶ ∏ᶜ (fun _ : σ => P) := Pi.lift πi
  have hπ : ∀ i, π ≫ Pi.π (fun _ : σ => P) i = πi i := fun i =>
    limit.lift_π (Fan.mk E πi) ⟨i⟩
  have hpoint : ∀ (X : Over (Spec (CommRingCat.of K))) (w : X ⟶ E) (i : σ),
      IsBlockMap (cX X) (fun j => (w ≫ eps).left.appTop (x (e.symm (i, j))))
        (w ≫ π ≫ Pi.π (fun _ : σ => P) i).left := by
    intro X w i
    have hc : w.left.appTop.hom.comp (cX E) = cX X := by
      have h1 : E.hom.appTop ≫ w.left.appTop = X.hom.appTop := by
        rw [← Scheme.Hom.comp_appTop, Over.w w]
      ext r
      exact congrArg (fun f => f ((Scheme.ΓSpecIso (CommRingCat.of K)).inv r)) h1
    have h2 := (hh i).comp w.left
    rw [hc] at h2
    rw [hπ]
    exact h2
  have actOver : γ[T, E] ≫ π = snd T E ≫ π := by
    refine Pi.hom_ext _ _ fun i => ?_
    refine Over.OverMorphism.ext ?_
    rw [Category.assoc, Category.assoc]
    have h1 := hpoint (T ⊗ E) γ[T, E] i
    have h2 := hpoint (T ⊗ E) (snd T E) i
    have h3 : (fun j => (γ[T, E] ≫ eps).left.appTop (x (e.symm (i, j)))) =
        fun j => ((χ (T ⊗ E) (fst T E) i : Γ((T ⊗ E).left, ⊤)ˣ) : Γ((T ⊗ E).left, ⊤)) *
          (snd T E ≫ eps).left.appTop (x (e.symm (i, j))) := by
      funext j
      have := hformE (T ⊗ E) (fst T E) (snd T E) (e.symm (i, j))
      rw [lift_fst_snd, Category.id_comp, Equiv.apply_symm_apply] at this
      exact this
    refine h1.unique (hcover _ _ i) ?_
    rw [h3]
    exact h2.smul _
  have free : ∀ (X : Over (Spec (CommRingCat.of K))) (v w : X ⟶ E), v ≫ π = w ≫ π →
      ∃! g : X ⟶ T, lift g v ≫ γ[T, E] = w := by
    intro X v w hvw
    have hunit : ∀ i, ∃ l : Γ(X.left, ⊤)ˣ, ∀ j,
        (w ≫ eps).left.appTop (x (e.symm (i, j))) =
          l * (v ≫ eps).left.appTop (x (e.symm (i, j))) := by
      intro i
      refine (hpoint X v i).exists_unit (hcover X v i) ?_
      rw [← Category.assoc, hvw, Category.assoc]
      exact hpoint X w i
    choose l hl using hunit
    refine ⟨(χ X).symm l, ?_, fun g hg => ?_⟩
    · change lift ((χ X).symm l) v ≫ γ[T, E] = w
      rw [← cancel_mono eps]
      refine Over.OverMorphism.ext (AffineSpace.hom_ext ?_ fun k => ?_)
      · exact (Over.w _).trans (Over.w _).symm
      · refine (hformE X _ v k).trans ?_
        rw [MulEquiv.apply_symm_apply]
        have := hl (e k).1 (e k).2
        rw [Prod.mk.eta, Equiv.symm_apply_apply] at this
        exact this.symm
    · have hgl : χ X g = l := by
        funext i
        refine Units.ext (eq_of_mul_generators _ (hcover X v i) _ _ fun j => ?_)
        have := hformE X g v (e.symm (i, j))
        rw [hg, Equiv.apply_symm_apply] at this
        exact this.symm.trans (hl i j)
      rw [← hgl, MulEquiv.symm_apply_apply]
  -- local sections
  have hsec : ∀ q : (∏ᶜ fun _ : σ => P).left, ∃ W : (∏ᶜ fun _ : σ => P).left.Opens, q ∈ W ∧
      ∃ s : W.toScheme ⟶ E.left, s ≫ π.left = W.ι := by
    intro q
    let Q : Over (Spec (CommRingCat.of K)) := ∏ᶜ fun _ : σ => P
    let pr (i : σ) : Q.left ⟶ Proj A := (Pi.π (fun _ : σ => P) i).left
    have htop : ⨆ j : κ, Proj.basicOpen A (MvPolynomial.X j) = ⊤ := by
      refine Proj.iSup_basicOpen_eq_top A _ ?_
      rw [MvPolynomial.irrelevant_eq_span_X]
    have hchoose : ∀ i, ∃ j : κ, pr i q ∈ Proj.basicOpen A (MvPolynomial.X j) := by
      intro i
      refine TopologicalSpace.Opens.mem_iSup.mp ?_
      rw [htop]
      trivial
    choose k hk using hchoose
    let W : Q.left.Opens :=
      ⟨⋂ i, ((pr i ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X (k i))) : Set Q.left),
        isOpen_iInter_of_finite fun i => (pr i ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X (k i))).2⟩
    have hqW : q ∈ W := by
      change q ∈ ⋂ i, _
      exact Set.mem_iInter.mpr hk
    refine ⟨W, hqW, ?_⟩
    let WS : Over (Spec (CommRingCat.of K)) := Over.mk (W.ι ≫ Q.hom)
    let jW : WS ⟶ Q := Over.homMk W.ι rfl
    have hr : ∀ i, ∃ r : κ → Γ(WS.left, ⊤), r (k i) = r (k i) ∧
        IsBlockMap (cX WS) r (jW ≫ Pi.π (fun _ : σ => P) i).left ∧
        WS.left.basicOpen (r (k i)) = ⊤ := by
      intro i
      let f : WS.left ⟶ Proj A := (jW ≫ Pi.π (fun _ : σ => P) i).left
      have hf : ⊤ ≤ f ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X (k i)) := by
        intro p _
        have hp : W.ι p ∈ W := p.2
        change p ∈ W.ι ⁻¹ᵁ (pr i ⁻¹ᵁ Proj.basicOpen A (MvPolynomial.X (k i)))
        exact Set.mem_iInter.mp hp i
      have hfc : f ≫ Proj.toSpecCoeff A = WS.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (cX WS)) := by
        rw [← hP]
        exact (Over.w (jW ≫ Pi.π (fun _ : σ => P) i)).trans
          (Stacks.AlgebraicGeometry.Scheme.toSpecΓ_comp_Spec_map_ΓSpecIso_inv_appTop WS.hom).symm
      have hb := isBlockMap_of_preimage_eq_top (c := cX WS) f hfc (k i) hf
      refine ⟨_, rfl, hb, ?_⟩
      rw [← hb.preimage]
      exact top_le_iff.mp hf
    choose r _ hr hrtop using hr
    let c : ULift.{u} (Fin d) → Γ(WS.left, ⊤) := fun n => r (e n).1 (e n).2
    let v : WS ⟶ V := Over.homMk (AffineSpace.homOfVector WS.hom c)
      (AffineSpace.homOfVector_over _ _)
    have hv : ∀ i j, v.left.appTop (x (e.symm (i, j))) = r i j := by
      intro i j
      refine (AffineSpace.homOfVector_appTop_coord _ _ _).trans ?_
      change r (e (e.symm (i, j))).1 (e (e.symm (i, j))).2 = _
      rw [Equiv.apply_symm_apply]
    obtain ⟨s, hs⟩ := hlift WS v fun i => by
      refine top_le_iff.mp (le_iSup_of_le (k i) ?_)
      rw [hv, hrtop]
    have hsπ : s ≫ π = jW := by
      refine Pi.hom_ext _ _ fun i => ?_
      refine Over.OverMorphism.ext ?_
      rw [Category.assoc]
      refine (hpoint WS s i).unique (hcover WS s i) ?_
      have h4 : (fun j => (s ≫ eps).left.appTop (x (e.symm (i, j)))) = r i := by
        funext j
        rw [hs, hv]
      rw [h4]
      exact hr i
    exact ⟨s.left, congrArg (fun f : WS ⟶ Q => f.left) hsπ⟩
  -- assemble the torsor
  have : LocallyOfFiniteType T.hom := by
    change LocallyOfFiniteType (DiagonalizableGroup.groupScheme K
      (SplitTorus.characterGroup σ)).X.hom
    infer_instance
  have : Flat T.hom := Stacks.KunnethLowDegree.flat_of_spec_field _
  have htors := isFppfGTorsor_of_local_sections (G := T) π actOver free hsec
  let Y : QuotientStackObj T V (∏ᶜ fun _ : σ => P) :=
    { E := E, π := π, act := actE, isTorsor := htors, eps := eps,
      isEquivariant := ⟨hsmul⟩ }
  refine ⟨Y, hopen, ⟨χ, hχaff, hact⟩, hrange, fun X w i => ?_⟩
  exact ⟨hcover X w i, hpoint X w i⟩

end HodgeAtoms.Stack
