module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Transport of the geometric-fibre condition of a forgotten-mark fibre contraction along
isomorphisms. Over the spectrum of an algebraically closed field `K`, let `A` and `A'` be
prestable maps whose pointed source curves are identified by `α`, compatibly with an injective
morphism `h` of targets, and let `r`, `r'` be morphisms out of their total spaces identified by
an isomorphism `β` of the codomains. If `r'` satisfies the fibre condition for the marking `x`,
so does `r`. -/
theorem forgottenMarkFibre_transport {K : Type u} [Field K] [IsAlgClosed K]
    {W W' : Scheme.{u}} {q : W ⟶ Spec (.of K)} {q' : W' ⟶ Spec (.of K)} {n : ℕ} (x : Fin n)
    (A : PrestableMap q n) (A' : PrestableMap q' n) {Y Y' : Scheme.{u}}
    (r : A.curve.total ⟶ Y) (r' : A'.curve.total ⟶ Y')
    (α : A.curve ≅ A'.curve) (h : W ⟶ W') (hinj : Function.Injective h)
    (hmap : A.map ≫ h = α.hom.hom ≫ A'.map) (β : Y ≅ Y') (hr : r ≫ β.hom = α.hom.hom ≫ r')
    (H : let exceptional : Prop := ∃ (E : Set A'.curve.total)
          (hE : A'.IsContractedComponent E),
          {A'.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ∧
          specialPointCount A'.curve hE.mem_irreducibleComponents.1.genericPoint = 3
        (IsIso r' ∨ exceptional) ∧ (exceptional ↔ ¬ IsIso r') ∧
        ∀ (E : Set A'.curve.total) (hE : A'.IsContractedComponent E),
          {A'.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E →
          specialPointCount A'.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
          ∃ (p : Y') (hp : IsClosed ({p} : Set Y')),
            r' ⁻¹' {p} = E ∧ (r' '' E).Subsingleton ∧
            let U : Y'.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
            IsIso (Limits.pullback.snd r' U.ι)) :
    let exceptional : Prop := ∃ (E : Set A.curve.total)
          (hE : A.IsContractedComponent E),
          {A.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ∧
          specialPointCount A.curve hE.mem_irreducibleComponents.1.genericPoint = 3
    (IsIso r ∨ exceptional) ∧ (exceptional ↔ ¬ IsIso r) ∧
    ∀ (E : Set A.curve.total) (hE : A.IsContractedComponent E),
      {A.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E →
      specialPointCount A.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ (p : Y) (hp : IsClosed ({p} : Set Y)),
        r ⁻¹' {p} = E ∧ (r '' E).Subsingleton ∧
        let U : Y.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
        IsIso (Limits.pullback.snd r U.ι) := by
  obtain ⟨hf1, hf2, hf3⟩ := H
  set a : A.curve.total ⟶ A'.curve.total := α.hom.hom with hadef
  set ai : A'.curve.total ⟶ A.curve.total := α.inv.hom with haidef
  have hai1 : a ≫ ai = 𝟙 _ := by
    have h1 := congrArg PointedPrestableFamily.Hom.hom α.hom_inv_id
    simpa only [PointedPrestableFamily.comp_hom, PointedPrestableFamily.id_hom] using h1
  have hai2 : ai ≫ a = 𝟙 _ := by
    have h1 := congrArg PointedPrestableFamily.Hom.hom α.inv_hom_id
    simpa only [PointedPrestableFamily.comp_hom, PointedPrestableFamily.id_hom] using h1
  have : IsIso a := ⟨ai, hai1, hai2⟩
  have hapt1 : ∀ y, ai (a y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, hai1]; rfl
  have hapt2 : ∀ y, a (ai y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, hai2]; rfl
  have hainj : Function.Injective a := fun y z hyz => by
    rw [← hapt1 y, hyz, hapt1]
  have hasurj : Function.Surjective a := fun y => ⟨ai y, hapt2 y⟩
  have hbpt1 : ∀ y, β.inv (β.hom y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, β.hom_inv_id]; rfl
  have hbpt2 : ∀ y, β.hom (β.inv y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, β.inv_hom_id]; rfl
  have hβinj : Function.Injective β.hom := fun y z hyz => by
    rw [← hbpt1 y, hyz, hbpt1]
  have hmk : a (A.curve.marking x (IsLocalRing.closedPoint K)) =
      A'.curve.marking x (IsLocalRing.closedPoint K) := by
    have h1 := Scheme.Hom.comp_apply (A.curve.marking x) a (IsLocalRing.closedPoint K)
    rw [α.hom.marking_comp_hom x] at h1
    exact h1.symm
  have hmapfun : ∀ y, h (A.map y) = A'.map (a y) := fun y => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hmap]
  have hrfun : ∀ y, β.hom (r y) = r' (a y) := fun y => by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hr]
  -- isomorphism of the fibre maps
  have hIsoIff : IsIso r ↔ IsIso r' := by
    constructor
    · intro hI
      have he : r' = ai ≫ r ≫ β.hom := by
        rw [hr, ← Category.assoc, hai2, Category.id_comp]
      rw [he]
      infer_instance
    · intro hI
      have he : r = a ≫ r' ≫ β.inv := by
        rw [← Category.assoc, ← hr, Category.assoc, β.hom_inv_id, Category.comp_id]
      rw [he]
      infer_instance
  -- contracted components, markings and special-point counts
  set eA : A.curve.total ≃ₜ A'.curve.total := Scheme.homeoOfIso (asIso a) with heA
  have heAa : ∀ y, eA y = a y := fun y => rfl
  have heAimg : ∀ E : Set A.curve.total, eA '' E = a '' E := fun E => by
    ext y; simp only [Set.mem_image, heAa]
  have hcontr : ∀ (E : Set A.curve.total) (E' : Set A'.curve.total), a '' E = E' →
      (A.IsContractedComponent E ↔ A'.IsContractedComponent E') := by
    rintro E E' rfl
    rw [PrestableMap.isContractedComponent_iff, PrestableMap.isContractedComponent_iff]
    have himg : A'.map '' (a '' E) = h '' (A.map '' E) := by
      rw [Set.image_image, Set.image_image]
      ext y; simp only [Set.mem_image, hmapfun]
    have hirr : E ∈ irreducibleComponents A.curve.total ↔
        a '' E ∈ irreducibleComponents A'.curve.total := by
      constructor
      · intro hE
        have h1 := (Stacks.Homeomorph.image_mem_irreducibleComponents eA) hE
        rwa [heAimg] at h1
      · intro hE
        have h1 := (Stacks.Homeomorph.image_mem_irreducibleComponents eA.symm) hE
        have h2 : eA.symm '' (a '' E) = E := by
          rw [← heAimg]
          ext y
          simp
        rwa [h2] at h1
    rw [himg, hirr]
    refine and_congr_right fun _ => ⟨fun hs => hs.image _, fun hs => ?_⟩
    have h1 := hs.preimage hinj
    rwa [Set.preimage_image_eq _ hinj] at h1
  have hmarkiff : ∀ (E : Set A.curve.total) (E' : Set A'.curve.total), a '' E = E' →
      ({A.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ↔
        {A'.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E') := by
    rintro E E' rfl
    rw [Set.singleton_subset_iff, Set.singleton_subset_iff, ← hmk, hainj.mem_set_image]
  have hcnt : ∀ (E : Set A.curve.total) (E' : Set A'.curve.total)
      (hE : A.IsContractedComponent E) (hE' : A'.IsContractedComponent E'), a '' E = E' →
      specialPointCount A.curve hE.mem_irreducibleComponents.1.genericPoint =
        specialPointCount A'.curve hE'.mem_irreducibleComponents.1.genericPoint := by
    intro E E' hE hE' hEE'
    have hgen : a hE.mem_irreducibleComponents.1.genericPoint =
        hE'.mem_irreducibleComponents.1.genericPoint := by
      have hirr := hE.mem_irreducibleComponents
      have hirr' := hE'.mem_irreducibleComponents
      refine IsGenericPoint.eq (S := E') ?_ ?_
      · rw [isGenericPoint_def, ← hEE']
        have hclη : closure ({hirr.1.genericPoint} : Set A.curve.total) = E :=
          isGenericPoint_def.1
            (hirr.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hirr))
        have hcl : closure ({a hirr.1.genericPoint} : Set A'.curve.total) =
            a '' closure ({hirr.1.genericPoint} : Set A.curve.total) := by
          have h1 := eA.image_closure ({hirr.1.genericPoint} : Set A.curve.total)
          rw [Set.image_singleton, heAa, heAimg] at h1
          exact h1.symm
        rw [hcl, hclη]
      · exact hirr'.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hirr')
    rw [specialPointCount_eq_of_prestableIso α, ← hgen]
  have hexc : (∃ (E : Set A.curve.total) (hE : A.IsContractedComponent E),
        {A.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount A.curve hE.mem_irreducibleComponents.1.genericPoint = 3) ↔
      (∃ (E' : Set A'.curve.total) (hE' : A'.IsContractedComponent E'),
        {A'.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E' ∧
        specialPointCount A'.curve hE'.mem_irreducibleComponents.1.genericPoint = 3) := by
    constructor
    · rintro ⟨E, hE, hm, hc⟩
      have hE' := (hcontr E _ rfl).1 hE
      exact ⟨a '' E, hE', (hmarkiff E _ rfl).1 hm, (hcnt E _ hE hE' rfl).symm.trans hc⟩
    · rintro ⟨E', hE', hm', hc'⟩
      have hEE' : a '' (a ⁻¹' E') = E' := Set.image_preimage_eq _ hasurj
      have hE := (hcontr _ E' hEE').2 hE'
      exact ⟨a ⁻¹' E', hE, (hmarkiff _ E' hEE').2 hm', (hcnt _ E' hE hE' hEE').trans hc'⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hf1 with h1 | h1
    · exact Or.inl (hIsoIff.2 h1)
    · exact Or.inr (hexc.2 h1)
  · rw [hIsoIff]
    exact hexc.trans hf2
  · intro E hE hm hc
    have hE' := (hcontr E _ rfl).1 hE
    obtain ⟨p', hp', hpre', hsub', hiso'⟩ :=
      hf3 (a '' E) hE' ((hmarkiff E _ rfl).1 hm) ((hcnt E _ hE hE' rfl).symm.trans hc)
    set eB : Y' ≃ₜ Y := Scheme.homeoOfIso β.symm with heB
    have hp : IsClosed ({β.inv p'} : Set Y) := by
      have h1 := eB.isClosed_image.mpr hp'
      rwa [Set.image_singleton] at h1
    refine ⟨β.inv p', hp, ?_, ?_, ?_⟩
    · ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      have h1 : r y = β.inv p' ↔ r' (a y) = p' := by
        rw [← hrfun]
        constructor
        · intro h2; rw [h2, hbpt2]
        · intro h2; rw [← h2, hbpt1]
      rw [h1, ← hainj.mem_set_image, ← hpre']
      rfl
    · intro u hu v hv
      obtain ⟨y, hy, rfl⟩ := hu
      obtain ⟨z, hz, rfl⟩ := hv
      apply hβinj
      rw [hrfun, hrfun]
      exact hsub' ⟨a y, ⟨y, hy, rfl⟩, rfl⟩ ⟨a z, ⟨z, hz, rfl⟩, rfl⟩
    · set U : Y.Opens := ⟨{β.inv p'}ᶜ, hp.isOpen_compl⟩ with hUdef
      set U' : Y'.Opens := ⟨{p'}ᶜ, hp'.isOpen_compl⟩ with hU'def
      have hiso'' : IsIso (Limits.pullback.snd r' U'.ι) := hiso'
      have hrange : Set.range ⇑(U.ι ≫ β.hom) = Set.range ⇑U'.ι := by
        ext y
        constructor
        · rintro ⟨⟨u, hu⟩, rfl⟩
          refine ⟨⟨β.hom u, ?_⟩, rfl⟩
          show β.hom u ∈ ({p'} : Set Y')ᶜ
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro h2
          apply hu
          show u = β.inv p'
          rw [← h2, hbpt1]
        · rintro ⟨⟨v, hv⟩, rfl⟩
          refine ⟨⟨β.inv v, ?_⟩, ?_⟩
          · show β.inv v ∈ ({β.inv p'} : Set Y)ᶜ
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            intro h2
            apply hv
            show v = p'
            rw [← hbpt2 v, h2, hbpt2]
          · show β.hom (β.inv v) = v
            exact hbpt2 v
      set eU := IsOpenImmersion.isoOfRangeEq (U.ι ≫ β.hom) U'.ι hrange with heUdef
      have heFac : eU.hom ≫ U'.ι = U.ι ≫ β.hom :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hsnd : Limits.pullback.snd r U.ι ≫ eU.hom =
          Limits.pullback.map r U.ι r' U'.ι a eU.hom β.hom hr heFac.symm ≫
            Limits.pullback.snd r' U'.ι :=
        (Limits.pullback.lift_snd _ _ _).symm
      have heq : Limits.pullback.snd r U.ι =
          (Limits.pullback.map r U.ι r' U'.ι a eU.hom β.hom hr heFac.symm ≫
            Limits.pullback.snd r' U'.ι) ≫ eU.inv := by
        rw [← hsnd, Category.assoc, eU.hom_inv_id, Category.comp_id]
      show IsIso (Limits.pullback.snd r U.ι)
      rw [heq]
      infer_instance

end HodgeAtoms
