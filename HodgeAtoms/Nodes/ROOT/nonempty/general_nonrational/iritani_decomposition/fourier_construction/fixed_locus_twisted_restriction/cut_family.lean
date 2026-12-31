module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_piece
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_section
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- A common étale chart with the standard split node, with section at
the origin and both punctured branches labelled. -/
inductive bigJFixedSplitChart {C S : Scheme.{0}} (π : C ⟶ S) (σ : S ⟶ C)
    (U : Fin 2 → C.Opens) (z : C) : Prop where
  | mk (R B : Type) (_ : CommRing R) (_ : CommRing B)
    (_ : Algebra (NodeAlgebra R 0) B) (_ : Algebra.Etale (NodeAlgebra R 0) B)
    (a : Spec (.of R) ⟶ S) (f : Spec (.of B) ⟶ C)
    (ha : Etale a) (hf : Etale f) (hz : z ∈ Set.range f)
    (eq : f ≫ π = Spec.algebraMap (NodeAlgebra R 0) B ≫ Spec.algebraMap R (NodeAlgebra R 0) ≫ a)
    (tr : let x := fun w : Fin 2 => algebraMap (NodeAlgebra R 0) B (coord (0 : R) w)
    (∀ w, f ⁻¹' Set.range (U w).ι = Set.range
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (x w)))))))
    (ker : let x := fun w : Fin 2 => algebraMap (NodeAlgebra R 0) B (coord (0 : R) w)
    σ.ker.comap f = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span {x 0} ⊔ Ideal.span {x 1})))).ker) : bigJFixedSplitChart π σ U z

/-- A labelled trace is the pullback of the model punctured branch. -/
theorem bigJFixed_cut_trace {C S : Scheme.{0}} {π : C ⟶ S} {σ : S ⟶ C}
    {U : Fin 2 → C.Opens} {z : C} (h : bigJFixedSplitChart π σ U z) (w : Fin 2) :
    ∃ (R : Type) (_ : CommRing R) (a : Spec (.of R) ⟶ S)
      (B : Scheme.{0}) (f : B ⟶ C) (g : B ⟶ Spec (.of (NodeAlgebra R 0))),
      Etale a ∧ Etale f ∧ Etale g ∧ z ∈ Set.range f ∧
      f ≫ π = g ≫ Spec.algebraMap R (NodeAlgebra R 0) ≫ a ∧
      f ⁻¹' Set.range (U w).ι = g ⁻¹' Set.range (Spec.map (CommRingCat.ofHom
        (algebraMap (NodeAlgebra R 0) (Localization.Away (coord (0 : R) w))))) := by
  obtain ⟨R,B,_,_,_,_,a,f,ha,hf,hz,eq,tr,_⟩ := h
  refine ⟨R,inferInstance,a,_,f,Spec.algebraMap (NodeAlgebra R 0) B,ha,hf,?_,hz,eq,?_⟩
  · exact etale_SpecMap_algebraMap B
  rw [tr w]
  let x := coord (0 : R) w
  let b := algebraMap (NodeAlgebra R 0) B
  change Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away (b x)))) =
    PrimeSpectrum.comap b ⁻¹' Set.range (PrimeSpectrum.comap
      (algebraMap (NodeAlgebra R 0) (Localization.Away x)))
  rw [PrimeSpectrum.localization_away_comap_range _ (b x),
    PrimeSpectrum.localization_away_comap_range _ x]
  rfl

/-- The two schematic closures cover the original curve with the prescribed
scheme-theoretic intersection. -/
theorem bigJFixed_cut_diagram {C S : Scheme.{0}} (π : C ⟶ S)
    (σ : S ⟶ C) [IsClosedImmersion σ] (U : Fin 2 → C.Opens) [∀ w, QuasiCompact (U w).ι]
    (hd : Disjoint (U 0 : Set C) (U 1)) (hc : (U 0 : Set C) ∪ U 1 = (Set.range σ)ᶜ)
    (h : ∀ y : S, bigJFixedSplitChart π σ U (σ y)) :
    (U 0).ι.ker ⊓ (U 1).ι.ker = ⊥ ∧ σ.ker = (U 0).ι.ker ⊔ (U 1).ι.ker := by
  apply bigJFixed_cut_intersection _ _ σ hd
  · intro z hz
    have no : z ∉ (U 0 : Set C) ∪ U 1 := by rw [hc]; exact fun h => h hz
    exact ⟨fun a => no (.inl a),fun a => no (.inr a)⟩
  intro z h₀ h₁
  have hz : z ∈ Set.range σ := by
    by_contra nh
    have mem : z ∈ (U 0 : Set C) ∪ U 1 := by rw [hc]; exact nh
    exact mem.elim h₀ h₁
  obtain ⟨y,rfl⟩ := hz
  obtain ⟨R,B,_,_,_,_,a,f,_,_,hf,_,tr,ker⟩ := h y
  exact ⟨R,B,inferInstance,inferInstance,inferInstance,inferInstance,f,inferInstance,hf,tr 0,tr 1,ker⟩

/-- Cut a genus-zero family along a labelled split section. Both closed pieces
are prestable of genus zero with smooth attaching sections. The square is
bicartesian and taking the labelled closures commutes with every base change. -/
theorem bigJFixed_cut_family {C S : Scheme.{0}} (π : C ⟶ S) [PrestableFamily π]
    (hg : Stack.GenusZero π) (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S)
    (U : Fin 2 → C.Opens) [∀ w, QuasiCompact (U w).ι]
    (hd : Disjoint (U 0 : Set C) (U 1)) (hc : (U 0 : Set C) ∪ U 1 = (Set.range σ)ᶜ)
    (h : ∀ y : S, bigJFixedSplitChart π σ U (σ y)) :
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
  intro X i
  have : IsClosedImmersion σ := σ.isClosedImmersion_of_comp_eq_id hs
  obtain ⟨s,t,es,et,_,_,pb,po,_⟩ :=
    bigJFixed_cut_section π σ hs _ _ (bigJFixed_cut_diagram π σ U hd hc h)
  let r : ∀ w, S ⟶ X w := Fin.cases s (Fin.cases t (fun j => Fin.elim0 j))
  have er (w) : r w ≫ i w = σ := by fin_cases w; exact es; exact et
  refine ⟨r,er,pb,po,?_⟩
  intro w
  have push : IsPushout (r w) (r (1-w)) (i w) (i (1-w)) := by
    fin_cases w; exact po; exact po.flip
  have dis : Disjoint (U w : Set C) (U (1-w)) := by fin_cases w; exact hd; exact hd.symm
  have cov : (U w : Set C) ∪ U (1-w) = (Set.range (r w ≫ i w))ᶜ := by
    rw [er]; fin_cases w; exact hc; exact (Set.union_comm _ _).trans hc
  have eq : r w ≫ i w ≫ π = 𝟙 S := by rw [← Category.assoc,er,hs]
  obtain ⟨hp,gen,sm,e,op,fac,comp⟩ := bigJFixed_cut_piece π hg push eq _ _
    (by simp [i]) dis cov (fun y => by
      rw [← Scheme.Hom.comp_apply,er]
      obtain ⟨R,_,a,B,f,g,ha,hf,hg,hz,eq,tr⟩ := bigJFixed_cut_trace (h y) w
      exact ⟨R,inferInstance,a,B,f,g,w,ha,hf,hg,hz,eq,tr⟩)
  refine ⟨hp,gen,sm,⟨e,op,fac,comp⟩,?_⟩
  intro T g
  have : IsOpenImmersion (e ≫ i w) := by rw [fac]; infer_instance
  have lift := bigJFixed_cut_lift π (i w) (r w) eq sm e comp g
  rw [fac] at lift
  exact lift

end HodgeAtoms
