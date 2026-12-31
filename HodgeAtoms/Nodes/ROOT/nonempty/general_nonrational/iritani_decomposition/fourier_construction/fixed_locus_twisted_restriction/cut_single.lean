module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_branch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_orient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_interfaces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_pair
import StacksFrontier.AlgebraicGeometry.FieldExtensionDescent.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- An unoriented split chart at a section. No choice of branch is specified. -/
inductive bigJFixedSectionChart {C S : Scheme.{0}} (π : C ⟶ S) (σ : S ⟶ C)
    (y : S) : Prop where
  | mk (R B : Type) (_ : CommRing R) (_ : CommRing B) (_ : IsNoetherianRing B)
    (_ : Algebra (NodeAlgebra R 0) B) (_ : Algebra.Etale (NodeAlgebra R 0) B)
    (_ : Algebra R B) (ρ : B →ₐ[R] R) (a : Spec (.of R) ⟶ S) (f : Spec (.of B) ⟶ C)
    (ha : Etale a) (hf : Etale f) (hy : y ∈ Set.range a)
    (eq : f ≫ π = Spec.algebraMap (NodeAlgebra R 0) B ≫ Spec.algebraMap R (NodeAlgebra R 0) ≫ a)
    (pb : IsPullback a (Spec.map (CommRingCat.ofHom ρ.toRingHom)) σ f)
    (hk : RingHom.ker ρ.toRingHom = Ideal.span {algebraMap (NodeAlgebra R 0) B (coord (0 : R) 0)} ⊔
      Ideal.span {algebraMap (NodeAlgebra R 0) B (coord (0 : R) 1)}) : bigJFixedSectionChart π σ y

/-- The two closures through the section orient an otherwise unlabelled chart. -/
theorem bigJFixed_section_chart {C S : Scheme.{0}} (π : C ⟶ S) (σ : S ⟶ C)
    [IsClosedImmersion σ] (U : Fin 2 → C.Opens) [∀ i, QuasiCompact (U i).ι]
    (hd : Disjoint (U 0 : Set C) (U 1)) (hc : (U 0 : Set C) ∪ U 1 = (Set.range σ)ᶜ)
    (y : S) (h : bigJFixedSectionChart π σ y) (hits : ∀ w, σ y ∈ closure (U w : Set C)) :
    bigJFixedSplitChart π σ U (σ y) := by
  obtain ⟨R,B,_,_,_,_,_,_,ρ,a,f,_,_,⟨p,rfl⟩,eq,pb,hk⟩ := h
  have : p.asIdeal.IsPrime := p.isPrime
  let P := p.asIdeal.comap ρ.toRingHom
  have : P.IsPrime := Ideal.comap_isPrime _ _
  let L := Localization.AtPrime P
  let k := Spec.map (CommRingCat.ofHom (algebraMap B L))
  let m := IsLocalRing.closedPoint L
  have e : k m = Spec.map (CommRingCat.ofHom ρ.toRingHom) p :=
    PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal (I := P))
  have em : f (k m) = σ (a p) := by rw [e,← Scheme.Hom.comp_apply,← pb.w]; rfl
  rw [← em]
  apply bigJFixed_cut_orient π σ U hd hc R B a f eq k m
  · rw [em]; exact hits
  · intro w
    exact (bigJFixed_local_branch ρ p.asIdeal hk w).2
  · exact (bigJFixed_origin_chart ρ σ f a pb _ _ hk).1

/-- Representatives in both halves of each fibre force both closures to
meet the node, hence label the split charts. -/
theorem bigJFixed_cut_label {C S : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S)
    (U : Fin 2 → C.Opens) [∀ w, QuasiCompact (U w).ι]
    (hd : Disjoint (U 0 : Set C) (U 1)) (hc : (U 0 : Set C) ∪ U 1 = (Set.range σ)ᶜ)
    (rep : ∀ w (y : S), ∃ x : C, π x = y ∧ x ∈ U w)
    (h : ∀ y : S, bigJFixedSectionChart π σ y) :
    ∀ y : S, bigJFixedSplitChart π σ U (σ y) := by
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id hs
  intro y
  apply bigJFixed_section_chart π σ U hd hc y (h y)
  intro w
  obtain ⟨x,hx,hu⟩ := rep w y
  fin_cases w
  · exact bigJFixed_cut_incidence π σ hs _ _ hd hc y x hx hu
  · exact bigJFixed_cut_incidence π σ hs _ _ hd.symm ((Set.union_comm _ _).trans hc) y x hx hu

/-- Partial normalization at an unoriented split node in a genus-zero family.
Two sections representing the punctured fibre components determine the closed
pieces, with smooth new markings, bicartesian gluing and arbitrary base change. -/
theorem bigJFixed_cut_single {D C S : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    (hg : Stack.GenusZero π) (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S)
    (h : ∀ y : S, bigJFixedSectionChart π σ y)
    (j : D ⟶ C) [IsOpenImmersion j] [QuasiCompact j] (hj : Set.range j = (Set.range σ)ᶜ)
    (f : D ⟶ S) (hf : j ≫ π = f)
    (hfp : Stacks.AlgebraicGeometry.FinitePresentation f) [Flat f] [GeometricallyReduced f]
    (r : Fin 2 → (S ⟶ D)) (hr : ∀ w, r w ≫ f = 𝟙 S)
    (lab : ∀ y : S, Function.Bijective (β := _root_.ConnectedComponents (f.fiber y)) fun w =>
      ((ConnectedAlongSection.mk D S f (r w) (hr w)).sectionPoint y : _root_.ConnectedComponents (f.fiber y))) :
    ∃ U : Fin 2 → C.Opens, (∀ w, QuasiCompact (U w).ι) ∧
      Disjoint (U 0 : Set C) (U 1) ∧ (U 0 : Set C) ∪ U 1 = Set.range j ∧
      (∀ w (y : S), (f.fiberι y ≫ j) ⁻¹' (U w : Set C) =
        (ConnectedAlongSection.mk D S f (r w) (hr w)).fiberComponent y) ∧
    let X := fun w => (U w).ι.ker.subscheme
    let i := fun w => (U w).ι.ker.subschemeι
    ∃ s : ∀ w, S ⟶ X w, (∀ w, s w ≫ i w = σ) ∧
      IsPullback (s 0) (s 1) (i 0) (i 1) ∧ IsPushout (s 0) (s 1) (i 0) (i 1) ∧
      ∀ w, ∃ _ : PrestableFamily (i w ≫ π), Stack.GenusZero (i w ≫ π) ∧
        Set.range (s w) ⊆ (i w ≫ π).smoothLocus ∧
        (∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ i w = (U w).ι ∧
          Set.range e = (Set.range (s w))ᶜ) ∧
        ∀ {T : Scheme.{0}} (g : T ⟶ S),
          (pullback.fst (pullback.fst π g) (U w).ι).ker = (i w).ker.comap (pullback.fst π g) := by
  obtain ⟨U,q,d,c,m,t,_⟩ := bigJFixed_cut_opens j f hfp r hr lab
  have hd := d (show (0 : Fin 2) ≠ 1 by decide)
  have hc : (U 0 : Set C) ∪ U 1 = Set.range j := by
    rw [← c]; ext z; simp only [Set.mem_union,Set.mem_iUnion]
    constructor
    · exact fun a => a.elim (fun b => ⟨0,b⟩) (fun b => ⟨1,b⟩)
    · rintro ⟨w,hw⟩
      fin_cases w; exact .inl hw; exact .inr hw
  have rep (w) (y : S) : ∃ x : C, π x = y ∧ x ∈ U w := by
    refine ⟨j (r w y),?_,m w y⟩
    rw [← Scheme.Hom.comp_apply,hf,← Scheme.Hom.comp_apply,hr]; rfl
  exact ⟨U,q,hd,hc,t,bigJFixed_cut_family π hg σ hs U hd (hc.trans hj)
    (bigJFixed_cut_label π σ hs U hd (hc.trans hj) rep h)⟩

end HodgeAtoms
