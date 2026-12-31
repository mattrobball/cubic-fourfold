module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineRigidity
import StacksFrontier.AlgebraicGeometry.Variety.Tangent.RationalPoint
import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ProjectiveLineDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.ProjectiveLineCompactification
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineRigidityOverRing
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.JacobsonSpace
import StacksFrontier.AlgebraicGeometry.Smooth.SmoothLocusAffine
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLinePoints
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.projective_triples»

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- **Sections over `Spec K` are determined by their underlying point.** Two morphisms
`f g : Spec K ⟶ X` over `Spec K` (that is, sections of `p : X ⟶ Spec K`) with the same
underlying point are equal: each factors through the residue-field point at that point via
`AlgebraicGeometry.sectionResidueFieldEquiv`, and the two residue-field isomorphisms agree
because both are inverse to the residue-field map of `p`. -/
theorem eq_of_apply_closedPoint_eq_of_comp_eq_id {K : Type u} [Field K] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of K)} {f g : Spec (.of K) ⟶ X}
    (hf : f ≫ p = 𝟙 _) (hg : g ≫ p = 𝟙 _)
    (h : f (IsLocalRing.closedPoint K) = g (IsLocalRing.closedPoint K)) : f = g := by
  classical
  -- The two ring-equivalence compositions are identities in `CommRingCat`.
  have hcomp : ∀ {R : Type u} [CommRing R] (e : R ≃+* K),
      (CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom =
        𝟙 (CommRingCat.of R)) ∧
      (CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom =
        𝟙 (CommRingCat.of K)) := by
    intro R _ e
    constructor <;> ext z <;> simp
  have hf_eq : Spec.map (CommRingCat.ofHom
        (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).toRingHom) ≫
      X.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = f :=
    Stacks.AlgebraicGeometry.specMap_sectionResidueFieldEquiv_comp_fromSpecResidueField p f hf
  have hg_eq : Spec.map (CommRingCat.ofHom
        (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).toRingHom) ≫
      X.fromSpecResidueField (g (IsLocalRing.closedPoint K)) = g :=
    Stacks.AlgebraicGeometry.specMap_sectionResidueFieldEquiv_comp_fromSpecResidueField p g hg
  have hf_p : X.fromSpecResidueField (f (IsLocalRing.closedPoint K)) ≫ p =
      Spec.map (CommRingCat.ofHom
        (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).symm.toRingHom) :=
    Stacks.AlgebraicGeometry.fromSpecResidueField_comp_eq_specMap_sectionResidueFieldEquiv_symm p f hf
  have hg_p : X.fromSpecResidueField (g (IsLocalRing.closedPoint K)) ≫ p =
      Spec.map (CommRingCat.ofHom
        (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).symm.toRingHom) :=
    Stacks.AlgebraicGeometry.fromSpecResidueField_comp_eq_specMap_sectionResidueFieldEquiv_symm p g hg
  -- Transport `g`'s residue-field equivalence along the equality of points, via `residueFieldCongr`.
  let φg : X.residueField (f (IsLocalRing.closedPoint K)) ⟶ CommRingCat.of K :=
    (X.residueFieldCongr h).hom ≫ CommRingCat.ofHom
      (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).toRingHom
  have hφg : Spec.map φg ≫ X.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = g := by
    have h1 : Spec.map φg = Spec.map (CommRingCat.ofHom
          (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).toRingHom) ≫
        Spec.map (X.residueFieldCongr h).hom :=
      Spec.map_comp _ _
    rw [h1, Category.assoc,
      AlgebraicGeometry.Scheme.residueFieldCongr_fromSpecResidueField h]
    exact hg_eq
  -- Both residue-field maps are inverse to `residueFieldMap p`, transported along `h`.
  have hsymm : CommRingCat.ofHom
        (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).symm.toRingHom ≫
      (X.residueFieldCongr h).hom =
      CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).symm.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hf_p, ← Category.assoc,
      AlgebraicGeometry.Scheme.residueFieldCongr_fromSpecResidueField h, hg_p]
  have heg_id' : CommRingCat.ofHom
        (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).symm.toRingHom ≫
      CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).toRingHom =
      𝟙 (CommRingCat.of K) :=
    (hcomp _).2
  have hA' : CommRingCat.ofHom
        (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).symm.toRingHom ≫ φg =
      𝟙 (CommRingCat.of K) := by
    calc CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).symm.toRingHom ≫ φg
        = CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).symm.toRingHom ≫
          ((X.residueFieldCongr h).hom ≫ CommRingCat.ofHom
            (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).toRingHom) := rfl
      _ = (CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).symm.toRingHom ≫
          (X.residueFieldCongr h).hom) ≫ CommRingCat.ofHom
            (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).toRingHom :=
          (Category.assoc _ _ _).symm
      _ = CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).symm.toRingHom ≫
          CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).toRingHom :=
          congrArg (fun ψ => ψ ≫ CommRingCat.ofHom
            (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p g hg).toRingHom) hsymm
      _ = 𝟙 (CommRingCat.of K) := heg_id'
  have hef_id : CommRingCat.ofHom
        (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).toRingHom ≫
      CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).symm.toRingHom =
      𝟙 (X.residueField (f (IsLocalRing.closedPoint K))) :=
    (hcomp _).1
  have hφ : φg = CommRingCat.ofHom
      (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).toRingHom := by
    calc φg = 𝟙 (X.residueField (f (IsLocalRing.closedPoint K))) ≫ φg :=
          (Category.id_comp φg).symm
      _ = (CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).toRingHom ≫
          CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).symm.toRingHom) ≫
          φg := by rw [hef_id]
      _ = CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).toRingHom ≫
          (CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).symm.toRingHom ≫
            φg) := Category.assoc _ _ _
      _ = CommRingCat.ofHom (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).toRingHom := by
          rw [hA', Category.comp_id]
  calc f = Spec.map (CommRingCat.ofHom
          (Stacks.AlgebraicGeometry.sectionResidueFieldEquiv p f hf).toRingHom) ≫
        X.fromSpecResidueField (f (IsLocalRing.closedPoint K)) := hf_eq.symm
    _ = Spec.map φg ≫ X.fromSpecResidueField (f (IsLocalRing.closedPoint K)) := by rw [hφ]
    _ = g := hφg

/-- **Finitely many automorphisms of `ℙ¹_K` preserving a finite set containing three affine
points.** Let `K` be a field, `T` a finite set of points of the projective line containing the
points `x = a`, `x = b`, `x = c` of the first chart for three distinct `a b c : K`. Then there
are only finitely many automorphisms of `ℙ¹_K` over `K` preserving `T`: such an automorphism is
determined by the images of the three points in `T`, since the quotient of two automorphisms
with the same images fixes the three points, hence is the identity. -/
theorem finite_projectiveLineAut_preserving_of_three_chartPoints_mem {K : Type u} [Field K]
    {T : Set (Stacks.AlgebraicGeometry.projectiveLine K)} (hT : T.Finite)
    {a b c : K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : Stacks.AlgebraicGeometry.projectiveLineXChartPoint a (IsLocalRing.closedPoint K) ∈ T)
    (hb : Stacks.AlgebraicGeometry.projectiveLineXChartPoint b (IsLocalRing.closedPoint K) ∈ T)
    (hc : Stacks.AlgebraicGeometry.projectiveLineXChartPoint c (IsLocalRing.closedPoint K) ∈ T) :
    Finite {σ : Stacks.AlgebraicGeometry.projectiveLine K ≅ Stacks.AlgebraicGeometry.projectiveLine K //
      σ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
        Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
      ∀ x ∈ T, σ.hom x ∈ T} := by
  classical
  have := hT.fintype
  let pts : Fin 3 → K := ![a, b, c]
  have hmem : ∀ i, Stacks.AlgebraicGeometry.projectiveLineXChartPoint (pts i)
      (IsLocalRing.closedPoint K) ∈ T := by
    intro i
    fin_cases i <;> first
      | simpa [pts] using ha
      | simpa [pts] using hb
      | simpa [pts] using hc
  refine Finite.of_injective (fun σ i => (⟨σ.val.hom
    (Stacks.AlgebraicGeometry.projectiveLineXChartPoint (pts i) (IsLocalRing.closedPoint K)),
    σ.property.2 _ (hmem i)⟩ : ↥T)) ?_
  intro σ₁ σ₂ hF
  have hpt : ∀ i, σ₁.val.hom
        (Stacks.AlgebraicGeometry.projectiveLineXChartPoint (pts i) (IsLocalRing.closedPoint K)) =
      σ₂.val.hom
        (Stacks.AlgebraicGeometry.projectiveLineXChartPoint (pts i) (IsLocalRing.closedPoint K)) := by
    intro i
    have hi := congrArg Subtype.val (congrFun hF i)
    exact hi
  have hmorph : ∀ i, Stacks.AlgebraicGeometry.projectiveLineXChartPoint (pts i) ≫ σ₁.val.hom =
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint (pts i) ≫ σ₂.val.hom := by
    intro i
    apply eq_of_apply_closedPoint_eq_of_comp_eq_id
      (p := Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
    · rw [Category.assoc, σ₁.property.1,
        Stacks.AlgebraicGeometry.projectiveLineXChartPoint_comp_structureMorphism]
    · rw [Category.assoc, σ₂.property.1,
        Stacks.AlgebraicGeometry.projectiveLineXChartPoint_comp_structureMorphism]
    · exact hpt i
  have hfix : ∀ i, Stacks.AlgebraicGeometry.projectiveLineXChartPoint (pts i) ≫
        (σ₁.val.hom ≫ σ₂.val.inv) =
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint (pts i) := by
    intro i
    rw [← Category.assoc, hmorph i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hover : (σ₁.val.hom ≫ σ₂.val.inv) ≫
        (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
      Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) := by
    rw [Category.assoc, σ₂.val.inv_comp_eq.2 σ₂.property.1.symm, σ₁.property.1]
  have hfixa : Stacks.AlgebraicGeometry.projectiveLineXChartPoint a ≫
        (σ₁.val.hom ≫ σ₂.val.inv) =
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint a := hfix 0
  have hfixb : Stacks.AlgebraicGeometry.projectiveLineXChartPoint b ≫
        (σ₁.val.hom ≫ σ₂.val.inv) =
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint b := hfix 1
  have hfixc : Stacks.AlgebraicGeometry.projectiveLineXChartPoint c ≫
        (σ₁.val.hom ≫ σ₂.val.inv) =
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint c := hfix 2
  have hid := Stacks.AlgebraicGeometry.eq_id_of_fix_three hover hab hac hbc hfixa hfixb hfixc
  apply Subtype.ext
  apply Iso.ext
  rw [← Category.comp_id σ₁.val.hom, ← σ₂.val.inv_hom_id, ← Category.assoc, hid,
    Category.id_comp]

/-- **The affine calculation.** A ring endomorphism `ψ` of `K[X]` over `K` (it fixes the
constants) which has an inverse `ψ'` over `K` and whose induced polynomial `ψ(X)` fixes
two distinct elements `a ≠ b` of `K` is the identity: `ψ(X)` has degree one, and a degree-one
polynomial fixing two points is `X`. -/
theorem ringHom_eq_id_of_comp_C_eq_of_eval_eq {K : Type u} [Field K]
    {ψ ψ' : Polynomial K →+* Polynomial K}
    (hψ : ψ.comp Polynomial.C = Polynomial.C)
    (_hψ' : ψ'.comp Polynomial.C = Polynomial.C)
    (hcomp : ψ.comp ψ' = RingHom.id _)
    {a b : K} (hab : a ≠ b)
    (ha : (ψ Polynomial.X).eval a = a) (hb : (ψ Polynomial.X).eval b = b) :
    ψ = RingHom.id _ := by
  have e' : (ψ' Polynomial.X).comp (ψ Polynomial.X) = Polynomial.X := by
    have h := congrArg (fun f : Polynomial K →+* Polynomial K ↦ f Polynomial.X) hcomp
    simp only [RingHom.comp_apply, RingHom.id_apply] at h
    rw [Stacks.AlgebraicGeometry.eq_eval₂RingHom_of_comp_C_eq hψ] at h
    simpa [Polynomial.comp] using h
  have hdegprod := congrArg Polynomial.natDegree e'
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at hdegprod
  have hdeg : (ψ Polynomial.X).natDegree = 1 := Nat.eq_one_of_mul_eq_one_left hdegprod
  have hX := Stacks.AlgebraicGeometry.eq_X_of_natDegree_eq_one_of_eval_eq hdeg hab ha hb
  rw [Stacks.AlgebraicGeometry.eq_eval₂RingHom_of_comp_C_eq hψ, hX]
  exact Polynomial.ringHom_ext (fun r ↦ by simp) (by simp)

/-- **An automorphism of `ℙ¹_K` over `K` fixing `∞` and two distinct points of the first
chart is the identity.** Restrict the automorphism to the first chart (it preserves the
chart because it fixes the only point outside it), where it is given by a polynomial
automorphism of `K[X]`; that polynomial has degree one and fixes the two points, hence is
`X`, and the automorphism is the identity on the dense first chart, hence everywhere. -/
theorem eq_id_of_fix_infinity_of_fix_two {K : Type u} [Field K]
    {σ : Stacks.AlgebraicGeometry.projectiveLine K ⟶ Stacks.AlgebraicGeometry.projectiveLine K} [IsIso σ]
    (hσ : σ ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
      Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
    {a b : K} (hab : a ≠ b)
    (hinf : σ.base (Stacks.AlgebraicGeometry.projectiveLineInfinity K) =
      Stacks.AlgebraicGeometry.projectiveLineInfinity K)
    (ha : Stacks.AlgebraicGeometry.projectiveLineXChartPoint a ≫ σ =
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint a)
    (hb : Stacks.AlgebraicGeometry.projectiveLineXChartPoint b ≫ σ =
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint b) : σ = 𝟙 _ := by
  have hleft : ∀ g h : Stacks.AlgebraicGeometry.projectiveLine K ⟶
        Stacks.AlgebraicGeometry.projectiveLine K, g ≫ h = 𝟙 _ →
      Function.LeftInverse h.base g.base := fun g h e x ↦ by
    change (g ≫ h).base x = x
    rw [e]
    rfl
  have hlift : ∀ g : Stacks.AlgebraicGeometry.projectiveLine K ⟶
        Stacks.AlgebraicGeometry.projectiveLine K, Function.Injective g.base →
      g.base (Stacks.AlgebraicGeometry.projectiveLineInfinity K) =
        Stacks.AlgebraicGeometry.projectiveLineInfinity K →
      ∃ ψ, Spec.map ψ ≫ Stacks.AlgebraicGeometry.projectiveLineXChart K =
        Stacks.AlgebraicGeometry.projectiveLineXChart K ≫ g := by
    intro g hg hginf
    refine ⟨Spec.preimage (AlgebraicGeometry.IsOpenImmersion.lift
      (Stacks.AlgebraicGeometry.projectiveLineXChart K)
      (Stacks.AlgebraicGeometry.projectiveLineXChart K ≫ g) ?_), by
        rw [Spec.map_preimage]
        exact AlgebraicGeometry.IsOpenImmersion.lift_fac ..⟩
    rintro _ ⟨w, rfl⟩
    change g.base ((Stacks.AlgebraicGeometry.projectiveLineXChart K).base w) ∈
      Set.range (Stacks.AlgebraicGeometry.projectiveLineXChart K).base
    rcases Stacks.AlgebraicGeometry.mem_range_projectiveLineXChart_or_eq_infinity
        (g.base ((Stacks.AlgebraicGeometry.projectiveLineXChart K).base w)) with hmem | hinfmem
    · exact hmem
    · exfalso
      apply Stacks.AlgebraicGeometry.projectiveLineInfinity_notMem_range_projectiveLineXChart K
      refine ⟨w, ?_⟩
      apply hg
      rw [hinfmem, hginf]
  obtain ⟨ψ, hσX⟩ := hlift σ (hleft σ (inv σ) (IsIso.hom_inv_id σ)).injective hinf
  have hinv : (inv σ).base (Stacks.AlgebraicGeometry.projectiveLineInfinity K) =
      Stacks.AlgebraicGeometry.projectiveLineInfinity K := by
    simpa [hinf] using hleft σ (inv σ) (IsIso.hom_inv_id σ)
      (Stacks.AlgebraicGeometry.projectiveLineInfinity K)
  obtain ⟨ψ', hτX⟩ := hlift (inv σ) (hleft (inv σ) σ (IsIso.inv_hom_id σ)).injective hinv
  have hστ : Spec.map ψ ≫ Spec.map ψ' = 𝟙 _ := by
    rw [← cancel_mono (Stacks.AlgebraicGeometry.projectiveLineXChart K), Category.assoc, hτX,
      ← Category.assoc, hσX, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  have hXstruct : Stacks.AlgebraicGeometry.projectiveLineXChart K ≫
        (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) :=
    Stacks.AlgebraicGeometry.projectiveLineXChart_comp_structureMorphism K
  have hlin : ψ.hom.comp Polynomial.C = Polynomial.C := by
    have e : Spec.map ψ ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
        Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) := by
      rw [← hXstruct, ← Category.assoc, hσX, Category.assoc, hσ]
    rw [← Spec.map_comp] at e
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have hinvσ : inv σ ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
      Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) :=
    (IsIso.inv_comp_eq σ).2 hσ.symm
  have hlin' : ψ'.hom.comp Polynomial.C = Polynomial.C := by
    have e : Spec.map ψ' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
        Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) := by
      rw [← hXstruct, ← Category.assoc, hτX, Category.assoc, hinvσ]
    rw [← Spec.map_comp] at e
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have hcomp : ψ.hom.comp ψ'.hom = RingHom.id _ := by
    have e : ψ' ≫ ψ = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hστ, Spec.map_id]
    have h := congrArg CommRingCat.Hom.hom e
    simpa using h
  have hfix : ∀ c : K, Stacks.AlgebraicGeometry.projectiveLineXChartPoint c ≫ σ =
        Stacks.AlgebraicGeometry.projectiveLineXChartPoint c →
      (ψ.hom Polynomial.X).eval c = c := by
    intro c h
    have hpt : Stacks.AlgebraicGeometry.projectiveLineXChartPoint c =
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) ≫
          Stacks.AlgebraicGeometry.projectiveLineXChart K := rfl
    rw [hpt, Category.assoc, ← hσX, ← Category.assoc, cancel_mono, ← Spec.map_comp] at h
    have h2 := congrArg (fun φ : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of K ↦
      φ.hom Polynomial.X) (Spec.map_injective h)
    simpa using h2
  have hψid : ψ.hom = RingHom.id _ :=
    ringHom_eq_id_of_comp_C_eq_of_eval_eq hlin hlin' hcomp hab (hfix a ha) (hfix b hb)
  have hψideq : ψ = 𝟙 _ := by
    apply CommRingCat.hom_ext
    simpa using hψid
  have hX : Stacks.AlgebraicGeometry.projectiveLineXChart K ≫ σ =
      Stacks.AlgebraicGeometry.projectiveLineXChart K ≫ 𝟙 _ := by
    rw [← hσX, hψideq, Spec.map_id, Category.id_comp, Category.comp_id]
  have hdens : AlgebraicGeometry.IsDominant (Stacks.AlgebraicGeometry.projectiveLineXChart K) :=
    ⟨Stacks.AlgebraicGeometry.denseRange_projectiveLineXChart K⟩
  exact AlgebraicGeometry.ext_of_isDominant_of_isSeparated
    (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
    (by rw [hσ, Category.id_comp]) (Stacks.AlgebraicGeometry.projectiveLineXChart K) hX

/-- **A constant-fixing map `K[X] → K` is evaluation.** A ring homomorphism
`ψ : K[X] →+* K` which fixes the coefficients (`ψ ∘ C = id`) is evaluation at `ψ(X)`. -/
theorem ringHom_eq_evalRingHom_of_comp_C_eq {K : Type u} [Field K]
    {ψ : Polynomial K →+* K} (hψ : ψ.comp Polynomial.C = RingHom.id K) :
    ψ = Polynomial.evalRingHom (ψ Polynomial.X) := by
  refine Polynomial.ringHom_ext' ?_ ?_
  · rw [hψ]
    ext r
    simp only [RingHom.id_apply, RingHom.comp_apply]
    rw [congrFun (Polynomial.coe_evalRingHom (ψ Polynomial.X)) (Polynomial.C r)]
    exact (Polynomial.eval_C).symm
  · rw [congrFun (Polynomial.coe_evalRingHom (ψ Polynomial.X)) Polynomial.X]
    exact (Polynomial.eval_X (x := ψ Polynomial.X)).symm

/-- **A section of the affine line is evaluation at one element.** A morphism
`σ : Spec K ⟶ Spec K[X]` which is a section of `Spec K[X] ⟶ Spec K` is the spectrum of
evaluation at the image of `X` under the corresponding ring map. -/
theorem eq_specMap_evalRingHom_of_comp_algebraMap {K : Type u} [Field K]
    {σ : Spec (.of K) ⟶ Spec (.of (Polynomial K))}
    (hσ : σ ≫ Spec.algebraMap K (Polynomial K) = 𝟙 _) :
    σ = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom
      ((Spec.preimage σ).hom Polynomial.X))) := by
  set ψ : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of K := Spec.preimage σ
  have hmap : Spec.map ψ = σ := Spec.map_preimage σ
  have hcomp : CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K) ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hmap, Spec.map_id]
    simpa [Spec.algebraMap, Polynomial.algebraMap_eq] using hσ
  have hring : ψ.hom.comp Polynomial.C = RingHom.id K := by
    simpa using congrArg CommRingCat.Hom.hom hcomp
  rw [← hmap]
  congr 1
  exact CommRingCat.hom_ext (ringHom_eq_evalRingHom_of_comp_C_eq hring)

/-- **Closed points of `ℙ¹` over an algebraically closed field are rational.**
Every closed point is the point at infinity or the point `x = a` of the first chart, for
some `a : K`, evaluated at the closed point of `Spec K`. -/
theorem eq_projectiveLineInfinity_or_eq_projectiveLineXChartPoint_closedPoint
    {K : Type u} [Field K] [IsAlgClosed K]
    {x : Stacks.AlgebraicGeometry.projectiveLine K}
    (hx : x ∈ closedPoints (Stacks.AlgebraicGeometry.projectiveLine K)) :
    x = Stacks.AlgebraicGeometry.projectiveLineInfinity K ∨
      ∃ a : K, x = Stacks.AlgebraicGeometry.projectiveLineXChartPoint a
        (IsLocalRing.closedPoint K) := by
  classical
  rcases Stacks.AlgebraicGeometry.mem_range_projectiveLineXChart_or_eq_infinity x with ⟨y, rfl⟩ | hinf
  · right
    have hy : y ∈ closedPoints (Spec (CommRingCat.of (Polynomial K))) :=
      preimage_closedPoints_subset
        (f := (Stacks.AlgebraicGeometry.projectiveLineXChart K).base)
        (Stacks.AlgebraicGeometry.projectiveLineXChart_base_injective (k := K))
        (AlgebraicGeometry.Scheme.Hom.continuous
          (Stacks.AlgebraicGeometry.projectiveLineXChart K)) hx
    have hyclosed : IsClosed ({y} : Set (Spec (CommRingCat.of (Polynomial K)))) :=
      mem_closedPoints_iff.mp hy
    let struct : Spec (CommRingCat.of (Polynomial K)) ⟶ Spec (CommRingCat.of K) :=
      Spec.algebraMap K (Polynomial K)
    have : LocallyOfFiniteType struct :=
      Stacks.AlgebraicGeometry.locallyOfFiniteType_specMap (R := K) (A := Polynomial K)
    let sec : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (Polynomial K)) :=
      AlgebraicGeometry.pointOfClosedPoint struct y hyclosed
    have hsec : sec = Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom
        ((Spec.preimage sec).hom Polynomial.X))) :=
      eq_specMap_evalRingHom_of_comp_algebraMap
        (AlgebraicGeometry.pointOfClosedPoint_comp struct y hyclosed)
    refine ⟨(Spec.preimage sec).hom Polynomial.X, ?_⟩
    rw [Stacks.AlgebraicGeometry.projectiveLineXChartPoint, ← hsec]
    have hpt : sec (IsLocalRing.closedPoint K) = y :=
      AlgebraicGeometry.pointOfClosedPoint_apply struct y hyclosed _
    calc (Stacks.AlgebraicGeometry.projectiveLineXChart K) y
        = (Stacks.AlgebraicGeometry.projectiveLineXChart K) (sec (IsLocalRing.closedPoint K)) := by
          rw [hpt]
      _ = (sec ≫ Stacks.AlgebraicGeometry.projectiveLineXChart K) (IsLocalRing.closedPoint K) := rfl
  · exact Or.inl hinf

/-- **Three closed points give three chart points, or infinity and two chart points.** -/
theorem exists_three_chartPoints_mem_or_infinity_of_three_le_ncard
    {K : Type u} [Field K] [IsAlgClosed K]
    {T : Set (Stacks.AlgebraicGeometry.projectiveLine K)} (hT : T.Finite)
    (hclosed : ∀ x ∈ T, x ∈ closedPoints (Stacks.AlgebraicGeometry.projectiveLine K))
    (hcard : 3 ≤ T.ncard) :
    (∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint a (IsLocalRing.closedPoint K) ∈ T ∧
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint b (IsLocalRing.closedPoint K) ∈ T ∧
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint c (IsLocalRing.closedPoint K) ∈ T) ∨
    (∃ a b : K, a ≠ b ∧
      Stacks.AlgebraicGeometry.projectiveLineInfinity K ∈ T ∧
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint a (IsLocalRing.closedPoint K) ∈ T ∧
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint b (IsLocalRing.closedPoint K) ∈ T) := by
  classical
  have := hT.fintype
  have h3 : 3 ≤ Fintype.card T := by
    simpa [Set.fintypeCard_eq_ncard] using hcard
  obtain ⟨e⟩ := (Function.Embedding.nonempty_iff_card_le (α := Fin 3) (β := T)).2
    (by simpa [Fintype.card_fin] using h3)
  let p : Stacks.AlgebraicGeometry.projectiveLine K := (e (0 : Fin 3)).1
  let q : Stacks.AlgebraicGeometry.projectiveLine K := (e (1 : Fin 3)).1
  let r : Stacks.AlgebraicGeometry.projectiveLine K := (e (2 : Fin 3)).1
  have hpT : p ∈ T := (e (0 : Fin 3)).2
  have hqT : q ∈ T := (e (1 : Fin 3)).2
  have hrT : r ∈ T := (e (2 : Fin 3)).2
  have hpq : p ≠ q := by
    intro h
    exact absurd (e.injective (Subtype.ext h)) (by decide : ((0 : Fin 3) ≠ 1))
  have hpr : p ≠ r := by
    intro h
    exact absurd (e.injective (Subtype.ext h)) (by decide : ((0 : Fin 3) ≠ 2))
  have hqr : q ≠ r := by
    intro h
    exact absurd (e.injective (Subtype.ext h)) (by decide : ((1 : Fin 3) ≠ 2))
  have hP := eq_projectiveLineInfinity_or_eq_projectiveLineXChartPoint_closedPoint
    (hclosed p hpT)
  have hQ := eq_projectiveLineInfinity_or_eq_projectiveLineXChartPoint_closedPoint
    (hclosed q hqT)
  have hR := eq_projectiveLineInfinity_or_eq_projectiveLineXChartPoint_closedPoint
    (hclosed r hrT)
  match hP, hQ, hR with
  | Or.inr ⟨a, ha⟩, Or.inr ⟨b, hb⟩, Or.inr ⟨c, hc⟩ =>
      left
      exact ⟨a, b, c,
        fun h => hpq (by rw [ha, hb, h]),
        fun h => hpr (by rw [ha, hc, h]),
        fun h => hqr (by rw [hb, hc, h]),
        by simpa [ha] using hpT, by simpa [hb] using hqT, by simpa [hc] using hrT⟩
  | Or.inl hp, Or.inr ⟨b, hb⟩, Or.inr ⟨c, hc⟩ =>
      right
      exact ⟨b, c, fun h => hqr (by rw [hb, hc, h]), by simpa [hp] using hpT,
        by simpa [hb] using hqT, by simpa [hc] using hrT⟩
  | Or.inr ⟨a, ha⟩, Or.inl hq, Or.inr ⟨c, hc⟩ =>
      right
      exact ⟨a, c, fun h => hpr (by rw [ha, hc, h]), by simpa [hq] using hqT,
        by simpa [ha] using hpT, by simpa [hc] using hrT⟩
  | Or.inr ⟨a, ha⟩, Or.inr ⟨b, hb⟩, Or.inl hr =>
      right
      exact ⟨a, b, fun h => hpq (by rw [ha, hb, h]), by simpa [hr] using hrT,
        by simpa [ha] using hpT, by simpa [hb] using hqT⟩
  | Or.inl hp, Or.inl hq, _ => exact absurd (hp.trans hq.symm) hpq
  | Or.inl hp, _, Or.inl hr => exact absurd (hp.trans hr.symm) hpr
  | _, Or.inl hq, Or.inl hr => exact absurd (hq.trans hr.symm) hqr

/-- **Finitely many automorphisms of `ℙ¹_K` preserving a finite set containing `∞` and two
affine points.** Let `K` be a field, `T` a finite set of points of the projective line
containing `∞` and the points `x = a`, `x = b` of the first chart for two distinct
`a b : K`. Then there are only finitely many automorphisms of `ℙ¹_K` over `K` preserving
`T`: such an automorphism is determined by the images of `∞`, `x = a` and `x = b` in `T`,
since the quotient of two automorphisms with the same images fixes `∞`, `a` and `b`, hence
is the identity. -/
theorem finite_projectiveLineAut_preserving_of_infinity_mem_of_two_chartPoints_mem
    {K : Type u} [Field K]
    {T : Set (Stacks.AlgebraicGeometry.projectiveLine K)} (hT : T.Finite)
    {a b : K} (hab : a ≠ b)
    (hinfmem : Stacks.AlgebraicGeometry.projectiveLineInfinity K ∈ T)
    (ha : Stacks.AlgebraicGeometry.projectiveLineXChartPoint a (IsLocalRing.closedPoint K) ∈ T)
    (hb : Stacks.AlgebraicGeometry.projectiveLineXChartPoint b (IsLocalRing.closedPoint K) ∈ T) :
    Finite {σ : Stacks.AlgebraicGeometry.projectiveLine K ≅ Stacks.AlgebraicGeometry.projectiveLine K //
      σ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
        Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
      ∀ x ∈ T, σ.hom x ∈ T} := by
  classical
  have := hT.fintype
  have hinfPt : Stacks.AlgebraicGeometry.projectiveLineInfinitySection K
        (IsLocalRing.closedPoint K) = Stacks.AlgebraicGeometry.projectiveLineInfinity K := by
    have hmem : Polynomial.X ∈ ((Stacks.AlgebraicGeometry.affineLineOriginHom K).base
        (IsLocalRing.closedPoint K)).asIdeal := by
      have h : (Stacks.AlgebraicGeometry.affineLineOriginHom K).base
            (IsLocalRing.closedPoint K) ∈
          Set.range (Stacks.AlgebraicGeometry.affineLineOriginHom K).base :=
        ⟨IsLocalRing.closedPoint K, rfl⟩
      rw [Stacks.AlgebraicGeometry.range_affineLineOriginHom] at h
      exact h
    have hbase := Stacks.AlgebraicGeometry.eq_affineLineOrigin_of_X_mem _ hmem
    rw [Stacks.AlgebraicGeometry.projectiveLineInfinitySection_eq]
    change (Stacks.AlgebraicGeometry.projectiveLineYChart K).base
        ((Stacks.AlgebraicGeometry.affineLineOriginHom K).base (IsLocalRing.closedPoint K)) = _
    rw [hbase]
    rfl
  let secs : Fin 3 → (Spec (.of K) ⟶ Stacks.AlgebraicGeometry.projectiveLine K) :=
    ![Stacks.AlgebraicGeometry.projectiveLineInfinitySection K,
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint a,
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint b]
  let pts : Fin 3 → Stacks.AlgebraicGeometry.projectiveLine K :=
    ![Stacks.AlgebraicGeometry.projectiveLineInfinity K,
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint a (IsLocalRing.closedPoint K),
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint b (IsLocalRing.closedPoint K)]
  have hsec : ∀ i, secs i (IsLocalRing.closedPoint K) = pts i := by
    intro i
    fin_cases i
    · simpa [secs, pts] using hinfPt
    · rfl
    · rfl
  have hmem : ∀ i, pts i ∈ T := by
    intro i
    fin_cases i
    · simpa [pts] using hinfmem
    · simpa [pts] using ha
    · simpa [pts] using hb
  have hsecstruct : ∀ i, secs i ≫
        (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) = 𝟙 _ := by
    intro i
    fin_cases i
    · simpa [secs] using
        Stacks.AlgebraicGeometry.projectiveLineInfinitySection_comp_structureMorphism K
    · simp [secs]
    · simp [secs]
  refine Finite.of_injective (fun σ i => (⟨σ.val.hom (pts i),
    σ.property.2 _ (hmem i)⟩ : ↥T)) ?_
  intro σ₁ σ₂ hF
  have hpt : ∀ i, σ₁.val.hom (pts i) = σ₂.val.hom (pts i) := by
    intro i
    have hi := congrArg Subtype.val (congrFun hF i)
    exact hi
  have hmorph : ∀ i, secs i ≫ σ₁.val.hom = secs i ≫ σ₂.val.hom := by
    intro i
    apply eq_of_apply_closedPoint_eq_of_comp_eq_id
      (p := Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
    · rw [Category.assoc, σ₁.property.1]
      exact hsecstruct i
    · rw [Category.assoc, σ₂.property.1]
      exact hsecstruct i
    · change σ₁.val.hom (secs i (IsLocalRing.closedPoint K)) =
        σ₂.val.hom (secs i (IsLocalRing.closedPoint K))
      rw [hsec i]
      exact hpt i
  have hfix : ∀ i, secs i ≫ (σ₁.val.hom ≫ σ₂.val.inv) = secs i := by
    intro i
    rw [← Category.assoc, hmorph i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hover : (σ₁.val.hom ≫ σ₂.val.inv) ≫
        (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
      Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) := by
    rw [Category.assoc, σ₂.val.inv_comp_eq.2 σ₂.property.1.symm, σ₁.property.1]
  have hfixinfpt : (σ₁.val.hom ≫ σ₂.val.inv).base
        (Stacks.AlgebraicGeometry.projectiveLineInfinity K) =
      Stacks.AlgebraicGeometry.projectiveLineInfinity K := by
    have h := congrArg (fun φ : Spec (.of K) ⟶ Stacks.AlgebraicGeometry.projectiveLine K ↦
      φ (IsLocalRing.closedPoint K)) (hfix 0)
    change (σ₁.val.hom ≫ σ₂.val.inv) (secs 0 (IsLocalRing.closedPoint K)) =
      secs 0 (IsLocalRing.closedPoint K) at h
    have hpt0 : secs 0 (IsLocalRing.closedPoint K) =
        Stacks.AlgebraicGeometry.projectiveLineInfinity K := hinfPt
    rwa [hpt0] at h
  have hfixa : Stacks.AlgebraicGeometry.projectiveLineXChartPoint a ≫
        (σ₁.val.hom ≫ σ₂.val.inv) =
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint a := hfix 1
  have hfixb : Stacks.AlgebraicGeometry.projectiveLineXChartPoint b ≫
        (σ₁.val.hom ≫ σ₂.val.inv) =
      Stacks.AlgebraicGeometry.projectiveLineXChartPoint b := hfix 2
  have hid := eq_id_of_fix_infinity_of_fix_two hover hab hfixinfpt hfixa hfixb
  apply Subtype.ext
  apply Iso.ext
  rw [← Category.comp_id σ₁.val.hom, ← σ₂.val.inv_hom_id, ← Category.assoc, hid,
    Category.id_comp]

/-- **Finitely many automorphisms of `ℙ¹_K` preserving at least three closed points.**
Let `K` be algebraically closed and `T` a finite set of closed points of the projective
line over `K`, with at least three elements. Then only finitely many automorphisms of
`ℙ¹_K` over `K` preserve `T`: three distinct points of `T` are either three points of the
first chart, or the point at infinity and two points of the first chart, and in each case
an automorphism preserving `T` is determined by the images of those points. -/
theorem finite_projectiveLineAut_preserving_of_three_le_ncard
    {K : Type u} [Field K] [IsAlgClosed K]
    {T : Set (Stacks.AlgebraicGeometry.projectiveLine K)} (hT : T.Finite)
    (hclosed : ∀ x ∈ T, x ∈ closedPoints (Stacks.AlgebraicGeometry.projectiveLine K))
    (hcard : 3 ≤ T.ncard) :
    Finite {σ : Stacks.AlgebraicGeometry.projectiveLine K ≅ Stacks.AlgebraicGeometry.projectiveLine K //
      σ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
        Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
      ∀ x ∈ T, σ.hom x ∈ T} := by
  classical
  rcases exists_three_chartPoints_mem_or_infinity_of_three_le_ncard hT hclosed hcard with
    ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ | ⟨a, b, hab, hinf, ha, hb⟩
  · exact finite_projectiveLineAut_preserving_of_three_chartPoints_mem hT hab hac hbc ha hb hc
  · exact finite_projectiveLineAut_preserving_of_infinity_mem_of_two_chartPoints_mem
      hT hab hinf ha hb

/-- **The projective line over a field has infinitely many closed points.** The projective
line is Jacobson (locally of finite type over `Spec K`), so its closed points are dense
(`closure_closedPoints`). If there were only finitely many, their union would be closed,
hence all points by density, making the line finite, contradicting
`AlgebraicGeometry.infinite_projectiveLine`. -/
theorem infinite_closedPoints_projectiveLine {K : Type u} [Field K] :
    (closedPoints (Stacks.AlgebraicGeometry.projectiveLine K)).Infinite := by
  classical
  intro hfin
  haveI : JacobsonSpace (Stacks.AlgebraicGeometry.projectiveLine K) :=
    AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace
      (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
  have hfam : ({({x} : Set (Stacks.AlgebraicGeometry.projectiveLine K)) |
      x ∈ closedPoints (Stacks.AlgebraicGeometry.projectiveLine K)}).Finite := by
    have h := hfin.image (fun x => ({x} : Set (Stacks.AlgebraicGeometry.projectiveLine K)))
    exact h
  have hclosed : IsClosed (closedPoints (Stacks.AlgebraicGeometry.projectiveLine K)) := by
    have hset : closedPoints (Stacks.AlgebraicGeometry.projectiveLine K) =
        ⋃₀ {({x} : Set (Stacks.AlgebraicGeometry.projectiveLine K)) |
          x ∈ closedPoints (Stacks.AlgebraicGeometry.projectiveLine K)} := by
      ext y
      simp [mem_closedPoints_iff]
    rw [hset]
    exact hfam.isClosed_sUnion (fun t ht => by
      obtain ⟨x, hx, rfl⟩ := ht
      exact mem_closedPoints_iff.mp hx)
  have huniv : closedPoints (Stacks.AlgebraicGeometry.projectiveLine K) = Set.univ := by
    have h1 := closure_closedPoints (X := Stacks.AlgebraicGeometry.projectiveLine K)
    rw [hclosed.closure_eq] at h1
    exact h1
  have hfinuniv : (Set.univ : Set (Stacks.AlgebraicGeometry.projectiveLine K)).Finite :=
    huniv ▸ hfin
  haveI : Finite ↥(Stacks.AlgebraicGeometry.projectiveLine K) :=
    Set.finite_univ_iff.mp hfinuniv
  exact Infinite.not_finite this

/-- **Infinitely many automorphisms of `ℙ¹_K` fix a finite set of at most two closed
points pointwise.** Let `K` be algebraically closed and `T` a finite set of closed points
of the projective line over `K` with at most two elements. Enlarge `T` inside the closed
points to a two-element set `{a, b}`. There are infinitely many closed points; pick one
`c` outside `{a, b}`. If the pointwise stabilizer of `T` were finite, the set of images
of `c` under it would be finite, so some closed point `d` outside `{a, b}` is not among
them; but triple transitivity (`exists_projectiveLineIso_apply_eq`) carries `(a, b, c)`
to `(a, b, d)`, giving a pointwise stabilizer element sending `c` to `d`, a contradiction.
-/
theorem not_finite_projectiveLineAut_pointwiseFixing_of_ncard_le_two
    {K : Type u} [Field K] [IsAlgClosed K]
    {T : Set (Stacks.AlgebraicGeometry.projectiveLine K)} (hT : T.Finite)
    (hclosed : ∀ x ∈ T, x ∈ closedPoints (Stacks.AlgebraicGeometry.projectiveLine K))
    (hcard : T.ncard ≤ 2) :
    ¬ Finite {σ : Stacks.AlgebraicGeometry.projectiveLine K ≅ Stacks.AlgebraicGeometry.projectiveLine K //
      σ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
        Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
      ∀ x ∈ T, σ.hom x = x} := by
  classical
  intro hfin
  obtain ⟨U, hUfin, hTU, hUsub, hUcard⟩ :=
    (infinite_closedPoints_projectiveLine (K := K)).exists_superset_ncard_eq
      (s := T) (t := closedPoints (Stacks.AlgebraicGeometry.projectiveLine K)) (k := 2)
      hclosed hT hcard
  obtain ⟨a, b, hab, hUeq⟩ := Set.ncard_eq_two.mp hUcard
  have haU : a ∈ U := by rw [hUeq]; simp
  have hbU : b ∈ U := by rw [hUeq]; simp
  have haIsClosed : IsClosed ({a} : Set (Stacks.AlgebraicGeometry.projectiveLine K)) :=
    mem_closedPoints_iff.mp (hUsub haU)
  have hbIsClosed : IsClosed ({b} : Set (Stacks.AlgebraicGeometry.projectiveLine K)) :=
    mem_closedPoints_iff.mp (hUsub hbU)
  obtain ⟨c, hcClosed, hcU⟩ :=
    (infinite_closedPoints_projectiveLine (K := K)).exists_notMem_finite hUfin
  have hcIsClosed : IsClosed ({c} : Set (Stacks.AlgebraicGeometry.projectiveLine K)) :=
    mem_closedPoints_iff.mp hcClosed
  haveI := hfin
  have hDfin : (Set.range (fun σ :
      {σ : Stacks.AlgebraicGeometry.projectiveLine K ≅ Stacks.AlgebraicGeometry.projectiveLine K //
        σ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
          Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
        ∀ x ∈ T, σ.hom x = x} => σ.1.hom c)).Finite :=
    Set.finite_range _
  obtain ⟨d, hdClosed, hdDU⟩ :=
    (infinite_closedPoints_projectiveLine (K := K)).exists_notMem_finite
      (hDfin.union hUfin)
  have hdD : d ∉ Set.range (fun σ :
      {σ : Stacks.AlgebraicGeometry.projectiveLine K ≅ Stacks.AlgebraicGeometry.projectiveLine K //
        σ.hom ≫ (Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) =
          Stacks.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K) ∧
        ∀ x ∈ T, σ.hom x = x} => σ.1.hom c) :=
    fun h => hdDU (Or.inl h)
  have hdU : d ∉ U := fun h => hdDU (Or.inr h)
  have hdIsClosed : IsClosed ({d} : Set (Stacks.AlgebraicGeometry.projectiveLine K)) :=
    mem_closedPoints_iff.mp hdClosed
  have hac : a ≠ c := fun h => hcU (h.symm ▸ haU)
  have hbc : b ≠ c := fun h => hcU (h.symm ▸ hbU)
  have had : a ≠ d := fun h => hdU (h.symm ▸ haU)
  have hbd : b ≠ d := fun h => hdU (h.symm ▸ hbU)
  obtain ⟨φ, hφover, hφa, hφb, hφc⟩ := exists_projectiveLineIso_apply_eq a b c a b d
    haIsClosed hbIsClosed hcIsClosed haIsClosed hbIsClosed hdIsClosed
    hab hac hbc hab had hbd
  have hφfix : ∀ x ∈ T, φ.hom x = x := by
    intro x hxT
    have hxU : x ∈ U := hTU hxT
    rw [hUeq] at hxU
    rcases (by simpa using hxU : x = a ∨ x = b) with rfl | rfl
    · exact hφa
    · exact hφb
  exact hdD ⟨⟨φ, hφover, hφfix⟩, hφc⟩

end

end HodgeAtoms.Stack
