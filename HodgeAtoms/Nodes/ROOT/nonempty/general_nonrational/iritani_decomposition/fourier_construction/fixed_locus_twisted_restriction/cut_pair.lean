module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_section
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_interfaces

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- Both nonempty halves of a punctured connected fibre approach the section. -/
theorem bigJFixed_cut_incidence {C S : Scheme.{0}} (π : C ⟶ S) [GeometricallyConnected π]
    (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S) (U V : C.Opens)
    (hd : Disjoint (U : Set C) V) (hc : (U : Set C) ∪ V = (Set.range σ)ᶜ)
    (y : S) (x : C) (hx : π x = y) (hu : x ∈ U) : σ y ∈ closure (U : Set C) := by
  by_contra hn
  have sec (z : S) : π (σ z) = z := by rw [← Scheme.Hom.comp_apply, hs]; rfl
  let W := (V : Set C) ∪ (closure (U : Set C))ᶜ
  have hsub : π ⁻¹' {y} ⊆ (U : Set C) ∪ W := by
    intro z hz
    by_cases h : z ∈ Set.range σ
    · obtain ⟨a,rfl⟩ := h
      change π (σ a) = y at hz
      rw [sec] at hz
      exact .inr (.inr (hz.symm ▸ hn))
    · have mem : z ∈ (U : Set C) ∪ V := hc.symm ▸ h
      exact mem.imp_right Or.inl
  have dis : Disjoint (U : Set C) W := Set.disjoint_left.mpr fun z hz hw =>
    hw.elim (Set.disjoint_left.mp hd hz) (fun h => h (subset_closure hz))
  have sub := (π.isConnected_preimage_singleton y).2.subset_left_of_subset_union
    U.isOpen (V.isOpen.union isClosed_closure.isOpen_compl) dis hsub ⟨x,hx,hu⟩
  exact hn (subset_closure (sub (show σ y ∈ π ⁻¹' {y} from sec y)))

/-- Cut at a section with split local charts. The two pieces are the schematic
closures of the labelled punctured components, and glue universally along the section. -/
theorem bigJFixed_cut_pair {X C S : Scheme.{0}} (π : C ⟶ S) [GeometricallyConnected π]
    (σ : S ⟶ C) [IsClosedImmersion σ] (hσ : σ ≫ π = 𝟙 S)
    (j : X ⟶ C) [IsOpenImmersion j] [QuasiCompact j] (hj : Set.range j = (Set.range σ)ᶜ)
    (f : X ⟶ S) (hf : j ≫ π = f)
    (hfp : Stacks.AlgebraicGeometry.FinitePresentation f) [Flat f] [GeometricallyReduced f]
    (s : Bool → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 S)
    (lab : ∀ y : S, Function.Bijective (β := _root_.ConnectedComponents (f.fiber y)) fun i =>
      ((ConnectedAlongSection.mk X S f (s i) (hs i)).sectionPoint y : _root_.ConnectedComponents (f.fiber y)))
    (charts : ∀ y : S, ∃ (R B : Type) (_ : CommRing R) (_ : IsLocalRing R)
      (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B) (_ : Algebra R B)
      (ρ : B →ₐ[R] R) (k : Spec (.of B) ⟶ C) (g : Spec (.of R) ⟶ S)
      (φ : NodeAlgebra R 0 →+* B), Flat k ∧ σ y ∈ Set.range k ∧
      IsPullback g (Spec.map (CommRingCat.ofHom ρ.toRingHom)) σ k ∧ φ.Flat ∧
      RingHom.ker ρ.toRingHom = Ideal.span {φ (coord 0 0)} ⊔ Ideal.span {φ (coord 0 1)}) :
    ∃ U : Bool → C.Opens, (∀ i, QuasiCompact (U i).ι) ∧
      Disjoint (U false : Set C) (U true) ∧ (U false : Set C) ∪ U true = Set.range j ∧
      (∀ i (y : S), (f.fiberι y ≫ j) ⁻¹' (U i : Set C) =
        (ConnectedAlongSection.mk X S f (s i) (hs i)).fiberComponent y) ∧
      let I := (U false).ι.ker
      let J := (U true).ι.ker
      I ⊓ J = ⊥ ∧ σ.ker = I ⊔ J ∧
    ∃ (s : S ⟶ I.subscheme) (t : S ⟶ J.subscheme),
      s ≫ I.subschemeι = σ ∧ t ≫ J.subschemeι = σ ∧
      IsClosedImmersion s ∧ IsClosedImmersion t ∧
      IsPullback s t I.subschemeι J.subschemeι ∧ IsPushout s t I.subschemeι J.subschemeι ∧
      ∀ {T X Y P : Scheme.{0}} (g : T ⟶ S)
        {xf : X ⟶ I.subscheme} {xs : X ⟶ T}, IsPullback xf xs (I.subschemeι ≫ π) g →
        ∀ {yf : Y ⟶ J.subscheme} {ys : Y ⟶ T}, IsPullback yf ys (J.subschemeι ≫ π) g →
        ∀ {pf : P ⟶ C} {ps : P ⟶ T}, IsPullback pf ps π g →
        ∀ {a : T ⟶ X} {b : T ⟶ Y} {i : X ⟶ P} {j : Y ⟶ P},
          a ≫ xf = g ≫ s → a ≫ xs = 𝟙 T → b ≫ yf = g ≫ t → b ≫ ys = 𝟙 T →
          i ≫ pf = xf ≫ I.subschemeι → i ≫ ps = xs → j ≫ pf = yf ≫ J.subschemeι →
          j ≫ ps = ys → IsPushout a b i j := by
  obtain ⟨U,q,d,c,m,t,_⟩ := bigJFixed_cut_opens j f hfp s hs lab
  have hd := d (show false ≠ true by decide)
  have hc : (U false : Set C) ∪ U true = Set.range j := by
    rw [← c]; ext z; simp [Bool.exists_bool]
  refine ⟨U,q,hd,hc,t,?_⟩
  rw [hj] at hc
  have hx (i : Bool) (y : S) : π (j (s i y)) = y := by
    rw [← Scheme.Hom.comp_apply, hf, ← Scheme.Hom.comp_apply, hs]; rfl
  have := q false
  have := q true
  suffices eq : (U false).ι.ker ⊓ (U true).ι.ker = ⊥ ∧
      σ.ker = (U false).ι.ker ⊔ (U true).ι.ker from
    ⟨eq.1, eq.2, bigJFixed_cut_section π σ hσ _ _ eq⟩
  apply bigJFixed_cut_intersection _ _ σ hd
  · intro z hz
    have no : z ∉ (U false : Set C) ∪ U true := by rw [hc]; exact fun h => h hz
    exact ⟨fun a => no (.inl a),fun a => no (.inr a)⟩
  intro z h₀ h₁
  have hz : z ∈ Set.range σ := by
    by_contra h
    have mem : z ∈ (U false : Set C) ∪ U true := by rw [hc]; exact h
    exact mem.elim h₀ h₁
  obtain ⟨y,rfl⟩ := hz
  obtain ⟨R,B,_,_,_,_,_,_,ρ,k,g,φ,hk,⟨p,hp⟩,pb,flat,ker⟩ := charts y
  obtain ⟨ψ,hψ,h⟩ := bigJFixed_cut_interfaces ρ σ k g pb φ flat ker _ _ hd hc p
    (by rw [hp]; exact bigJFixed_cut_incidence π σ hσ _ _ hd hc y _ (hx false y) (m false y))
    (by rw [hp]; exact bigJFixed_cut_incidence π σ hσ _ _ hd.symm ((Set.union_comm _ _).trans hc) y _ (hx true y) (m true y))
  let := ψ.toAlgebra
  exact ⟨R,B,inferInstance,inferInstance,this,RingHom.flat_algebraMap_iff.mp hψ,k,hk,⟨p,hp⟩,h⟩

end HodgeAtoms
