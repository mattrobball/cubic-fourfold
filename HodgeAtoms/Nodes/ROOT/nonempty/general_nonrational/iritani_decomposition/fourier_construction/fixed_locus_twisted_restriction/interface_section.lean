module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_node
public import TauCeti.AlgebraicGeometry.Curves.Node.SingularLocus
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Etale
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- If a smoothing parameter vanishes in a local ring, a principal
neighbourhood of the point lifts through its zero subscheme. -/
theorem bigJFixed_smoothing_open {R : Type} [CommRing R] (a : R)
    (x : Spec (.of (R ⧸ Ideal.span {a}))) :
    let p := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))
    let I := (p x).asIdeal
    ∀ [_i : I.IsPrime], algebraMap R (Localization.AtPrime I) a = 0 →
    ∃ (D : Scheme.{0}) (v : D ⟶ Spec (.of (R ⧸ Ideal.span {a}))), x ∈ Set.range v ∧ Etale (v ≫ p) := by
  intro p I h ha
  obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff I.primeCompl (Localization.AtPrime I) a).mp ha
  let L := Localization.Away (s.val : R)
  have hz : algebraMap R L a = 0 :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers s.val) L a).mpr ⟨⟨s.val,Submonoid.mem_powers _⟩,hs⟩
  let l := Ideal.Quotient.lift (Ideal.span {a}) (algebraMap R L)
    (fun _ hx => (show Ideal.span {a} ≤ RingHom.ker (algebraMap R L) from
      (Ideal.span_singleton_le_iff_mem _).mpr hz) hx)
  let v := Spec.map (CommRingCat.ofHom l)
  have eq : v ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R L)) := by
    unfold v p
    rw [← Spec.map_comp]
    rfl
  have : IsClosedImmersion p := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have mem : p x ∈ Set.range (v ≫ p) := by
    rw [eq]
    change p x ∈ Set.range (PrimeSpectrum.comap (algebraMap R L))
    rw [PrimeSpectrum.localization_away_comap_range L (s.val : R)]
    exact s.property
  obtain ⟨z,hz'⟩ := mem
  exact ⟨_,v,⟨z,(IsClosedImmersion.isClosedEmbedding p).injective hz'⟩,by rw [eq]; infer_instance⟩

/-- The singular subscheme on a common chart is étale over the zero
subscheme of the smoothing parameter, with its full scheme structure. -/
theorem bigJFixed_singular_chart {R : Type} [CommRing R] (a : R)
    {W : Scheme.{0}} [W.Over (Spec (.of R))]
    [SyntomicOfRelativeDimension 1 (W ↘ Spec (.of R))]
    (ψ : W ⟶ Spec (.of (NodeAlgebra R a))) [Etale ψ]
    (h : ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = (W ↘ Spec (.of R))) :
    ∃ v : (W.singularLocus R).subscheme ⟶ Spec (.of (R ⧸ Ideal.span {a})),
      Etale v ∧ v ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a}))) =
        (W.singularLocus R).subschemeι ≫ (W ↘ Spec (.of R)) := by
  let : (Spec (.of (NodeAlgebra R a))).Over (Spec (.of R)) :=
    ⟨Spec.map (CommRingCat.ofHom (algebraMap R (NodeAlgebra R a)))⟩
  let : Flat (Spec (.of (NodeAlgebra R a)) ↘ Spec (.of R)) := flat_spec a
  let : LocallyOfFinitePresentation (Spec (.of (NodeAlgebra R a)) ↘ Spec (.of R)) :=
    locallyOfFinitePresentation_SpecMap_algebraMap R (NodeAlgebra R a)
  let : PureRelativeDimension 1 (Spec (.of (NodeAlgebra R a)) ↘ Spec (.of R)) :=
    pureRelativeDimension_spec a
  have : ψ.IsOver (Spec (.of R)) := ⟨h⟩
  have b := Scheme.isPullback_singularLocus_subschemeι_of_etale (R := R) ψ
  let l := (W.singularLocus R).subschemeMap _ ψ
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr (Scheme.singularLocus_eq_comap_of_etale ψ).ge)
  have : Etale l := MorphismProperty.of_isPullback (P := @Etale) b inferInstance
  refine ⟨l ≫ (singularLocusIso a).hom,inferInstance,?_⟩
  rw [Category.assoc,singularLocusIso_hom_comp,← Category.assoc]
  unfold l
  rw [← b.w,Category.assoc]
  exact congrArg ((W.singularLocus R).subschemeι ≫ ·) h

/-- Nontrivial product of the two tangent scalars on a common formally
étale refinement over the local base forces an actual family of nodes
over an étale neighbourhood of the original point. -/
theorem bigJFixed_interface_section {R : Type} [CommRing R] (a : R)
    {X W : Scheme.{0}} [X.Over (Spec (.of R))] [W.Over (Spec (.of R))]
    [PrestableFamily (X ↘ Spec (.of R))] [SyntomicOfRelativeDimension 1 (W ↘ Spec (.of R))]
    (g : W ⟶ X) [Etale g] [g.IsOver (Spec (.of R))]
    (ψ : W ⟶ Spec (.of (NodeAlgebra R a))) [Etale ψ]
    (h : ψ ≫ Spec.algebraMap R (NodeAlgebra R a) = (W ↘ Spec (.of R)))
    (w : W) (hw : g w ∉ (X ↘ Spec (.of R)).smoothLocus) :
    let I := ((W ↘ Spec (.of R)) w).asIdeal
    ∀ [_i : I.IsPrime],
    let L := Localization.AtPrime I
    let b := algebraMap R L a
    ∀ {B : Type} [CommRing B] [IsLocalRing B] [Algebra L B] [IsLocalHom (algebraMap L B)]
      [Algebra (NodeAlgebra L b) B] [IsScalarTower L (NodeAlgebra L b) B]
      [Algebra.FormallyEtale (NodeAlgebra L b) B] [Module.Flat (NodeAlgebra L b) B]
      (φ : NodeAlgebra L b →ₐ[L] B), φ.toRingHom.FormallyEtale →
      (∀ i, IsLocalRing.residue B (algebraMap (NodeAlgebra L b) B (coord b i)) = 0) →
      ∀ weights : Fin 2 → IsLocalRing.ResidueField B, weights 0 * weights 1 ≠ 1 →
      (∀ (D : Derivation L B (IsLocalRing.ResidueField B)) i,
         D (φ (coord b i)) = weights i * D (algebraMap (NodeAlgebra L b) B (coord b i))) →
      ∃ (D : Scheme.{0}) (s : D ⟶ (X.singularLocus R).subscheme),
        Etale (s ≫ (X.singularLocus R).subschemeι ≫ (X ↘ Spec (.of R))) ∧
        g w ∈ Set.range (s ≫ (X.singularLocus R).subschemeι) := by
  intro I hI L b B _ _ _ _ _ _ _ _ φ hφ hn weights hprod hd
  have hb : algebraMap R (Localization.AtPrime I) a = 0 := bigJFixed_etale_node b φ hφ hn weights hprod hd
  let k := (W.singularLocus R).subschemeι
  have hit : w ∈ Set.range k := by
    unfold k
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.singularLocus_eq_comap_of_etale g,
      Scheme.IdealSheafData.support_comap]
    exact (X.mem_support_singularLocus_iff_notMem_smoothLocus (R := R) (g w)).mpr hw
  obtain ⟨z,hz⟩ := hit
  obtain ⟨v,hv,eq⟩ := bigJFixed_singular_chart a ψ h
  let p := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))
  have ze : p (v z) = (W ↘ Spec (.of R)) w := by
    rw [← Scheme.Hom.comp_apply,eq,Scheme.Hom.comp_apply,show _ = w from hz]
  have localZero : ∀ [i : (p (v z)).asIdeal.IsPrime],
      algebraMap R (Localization.AtPrime (p (v z)).asIdeal) a = 0 := by
    rw [ze]; intro; exact hb
  obtain ⟨D,l,hl,he⟩ := bigJFixed_smoothing_open a (v z) (_i := (p (v z)).isPrime) (localZero (i := (p (v z)).isPrime))
  let r := pullback.fst v l
  have hr : z ∈ Set.range r := by
    rw [show r = pullback.fst v l from rfl,Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback _ _)]
    exact hl
  let s := (W.singularLocus R).subschemeMap (X.singularLocus R) g
    (Scheme.IdealSheafData.le_map_iff_comap_le.mpr (Scheme.singularLocus_eq_comap_of_etale g).ge)
  have sj : s ≫ (X.singularLocus R).subschemeι = k ≫ g :=
    (Scheme.isPullback_singularLocus_subschemeι_of_etale (R := R) g).w.symm
  have gg := (inferInstance : g.IsOver (Spec (.of R))).comp_over
  refine ⟨_,r ≫ s,?_,?_⟩
  · rw [Category.assoc,← Category.assoc s,sj,Category.assoc,gg,← eq,← Category.assoc,
      show r ≫ v = pullback.snd v l ≫ l from pullback.condition,Category.assoc]
    infer_instance
  · obtain ⟨y,hy⟩ := hr
    refine ⟨y,?_⟩
    rw [Category.assoc,sj,Scheme.Hom.comp_apply,hy,Scheme.Hom.comp_apply,hz]

end HodgeAtoms
