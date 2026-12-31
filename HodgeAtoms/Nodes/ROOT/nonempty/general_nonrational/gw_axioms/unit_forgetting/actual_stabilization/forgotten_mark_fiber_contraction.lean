module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.fibre_iso.normalization_iso
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.FibrePowerBaseChange
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The geometric-fiber condition for a morphism `ρ` over the base from a prestable map `F` to a
prestable map `G`, relative to a marking `x` of `F`. On each geometric fiber, `ρ` is an
isomorphism unless the component through `x` is contracted by `F` and has exactly three special
points. In that case `ρ` sends this component to one closed point and is an isomorphism over the
complement of that point. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction"]
def IsForgottenMarkFiberContraction {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    (F : PrestableMap q n) (G : PrestableMap q m) (x : Fin n)
    (ρ : F.curve.total ⟶ G.curve.total) (hρ : ρ ≫ G.curve.toBase = F.curve.toBase) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
    let Fₜ := F.pullback t
    let Gₜ := G.pullback t
    let rₜ : Fₜ.curve.total ⟶ Gₜ.curve.total :=
      pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp)
    let exceptional : Prop := ∃ (E : Set Fₜ.curve.total)
      (hE : Fₜ.IsContractedComponent E),
      {Fₜ.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ∧
      specialPointCount Fₜ.curve hE.mem_irreducibleComponents.1.genericPoint = 3
    (IsIso rₜ ∨ exceptional) ∧ (exceptional ↔ ¬ IsIso rₜ) ∧
    ∀ (E : Set Fₜ.curve.total) (hE : Fₜ.IsContractedComponent E),
      {Fₜ.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E →
      specialPointCount Fₜ.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ (p : Gₜ.curve.total) (hp : IsClosed ({p} : Set Gₜ.curve.total)),
        rₜ ⁻¹' {p} = E ∧
        (rₜ '' E).Subsingleton ∧
        let U : Gₜ.curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
        IsIso (Limits.pullback.snd rₜ U.ι)

/-- The special-point count of a pointed prestable family at a point equals that of an
isomorphic pointed prestable family over the same base at the corresponding point. -/
private theorem specialPointCount_eq_of_iso {T : Scheme.{u}} {n : ℕ}
    {C C' : PointedPrestableFamily T n} (e : C.total ⟶ C'.total) [IsIso e]
    (hbase : e ≫ C'.toBase = C.toBase)
    (hmark : ∀ i : Fin n, C.marking i ≫ e = C'.marking i) (η : C.total) :
    specialPointCount C η = specialPointCount C' (e η) := by
  obtain ⟨ψ, hψ⟩ := exists_normalization_fromSpecResidueField_iso e η
  have heinj : Function.Injective e := by
    intro a b hab
    have h := congrArg (⇑(CategoryTheory.inv e)) hab
    simpa [← Scheme.Hom.comp_apply] using h
  have hψinj : Function.Injective ψ.hom := by
    intro a b hab
    have h := congrArg (⇑ψ.inv) hab
    simpa [Scheme.Hom.comp_apply] using h
  have hsmooth : C.toBase.smoothLocus = e ⁻¹ᵁ C'.toBase.smoothLocus := by
    have h := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso (CategoryTheory.asIso e)
      (Iso.refl T) C.toBase C'.toBase (by simpa using hbase)
    simpa using h
  have hpt : ∀ x : (C.total.fromSpecResidueField η).normalization,
      (C'.total.fromSpecResidueField (e η)).fromNormalization (ψ.hom x) =
        e ((C.total.fromSpecResidueField η).fromNormalization x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hψ]
  have hmem : ∀ x : (C.total.fromSpecResidueField η).normalization,
      ((C.total.fromSpecResidueField η).fromNormalization x ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, (C.total.fromSpecResidueField η).fromNormalization x ∈
          Set.range (C.marking i)) ↔
      ((C'.total.fromSpecResidueField (e η)).fromNormalization (ψ.hom x) ∉
          C'.toBase.smoothLocus ∨
        ∃ i : Fin n, (C'.total.fromSpecResidueField (e η)).fromNormalization (ψ.hom x) ∈
          Set.range (C'.marking i)) := by
    intro x
    rw [hpt x]
    constructor
    · rintro (h | ⟨i, t, ht⟩)
      · left
        intro hmem'
        apply h
        rw [hsmooth]
        exact hmem'
      · right
        refine ⟨i, t, ?_⟩
        rw [← ht, ← Scheme.Hom.comp_apply, hmark i]
    · rintro (h | ⟨i, t, ht⟩)
      · left
        intro hmem'
        apply h
        rw [hsmooth] at hmem'
        exact hmem'
      · right
        refine ⟨i, t, ?_⟩
        apply heinj
        rw [← Scheme.Hom.comp_apply, hmark i, ht]
  unfold specialPointCount
  rw [← Set.ncard_image_of_injective _ hψinj]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).1 hx
  · intro hy
    have h2 : ψ.hom (ψ.inv y) = y := by
      rw [← Scheme.Hom.comp_apply, ψ.inv_hom_id]
      rfl
    refine ⟨ψ.inv y, ?_, h2⟩
    refine (hmem (ψ.inv y)).2 ?_
    rw [h2]
    exact hy

/-- Precomposing a forgotten-mark fibre contraction with an isomorphism of prestable
maps over the base gives a forgotten-mark fibre contraction from the source map. -/
theorem isForgottenMarkFiberContraction_precomp_iso {V S : Scheme.{u}} {q : V ⟶ S}
    {n m : ℕ} {F F' : PrestableMap q n} {G : PrestableMap q m} (x : Fin n)
    (α : F.curve.total ⟶ F'.curve.total) [IsIso α]
    (hαbase : α ≫ F'.curve.toBase = F.curve.toBase)
    (hαmark : ∀ i : Fin n, F.curve.marking i ≫ α = F'.curve.marking i)
    (hαmap : α ≫ F'.map = F.map)
    {ρ' : F'.curve.total ⟶ G.curve.total}
    {hρ' : ρ' ≫ G.curve.toBase = F'.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F' G x ρ' hρ')
    {hρ : (α ≫ ρ') ≫ G.curve.toBase = F.curve.toBase} :
    IsForgottenMarkFiberContraction F G x (α ≫ ρ') hρ := by
  intro K _ _ t
  obtain ⟨hf1, hf2, hf3⟩ := hfiber K t
  set Ft := F.pullback t with hFt
  set Ft' := F'.pullback t with hFt'
  set Gt := G.pullback t with hGt
  set αP : F ⟶ F' := ⟨⟨α, hαbase, hαmark⟩, hαmap⟩ with hαPdef
  set αtP : Ft ⟶ Ft' := PrestableMap.pullbackMap t αP with hαtPdef
  set αt : Ft.curve.total ⟶ Ft'.curve.total := αtP.curve.hom with hαtdef
  have hαtbase : αt ≫ Ft'.curve.toBase = Ft.curve.toBase := αtP.curve.hom_comp_toBase
  have hαtmark : ∀ i : Fin n, Ft.curve.marking i ≫ αt = Ft'.curve.marking i :=
    fun i ↦ αtP.curve.marking_comp_hom i
  have hαtmap : αt ≫ Ft'.map = Ft.map := αtP.hom_comp_map
  haveI : IsIso αP := (PrestableMap.isIso_iff_isIso_hom αP).2
    (inferInstanceAs (IsIso α))
  haveI : IsIso αtP := by
    show IsIso (PrestableMap.pullbackMap t αP)
    exact Functor.map_isIso (PrestableMap.pullbackFunctor t) αP
  haveI : IsIso αt := (PrestableMap.isIso_iff_isIso_hom αtP).1 inferInstance
  set eIso : Ft.curve.total ≅ Ft'.curve.total := asIso αt with heIso
  have hαtinj : Function.Injective αt := by
    intro a b hab
    have h := congrArg (⇑(CategoryTheory.inv αt)) hab
    simpa [← Scheme.Hom.comp_apply] using h
  have hαtsurj : Function.Surjective αt := by
    intro y
    refine ⟨(CategoryTheory.inv αt) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.inv_hom_id]
    rfl
  have hαtinv : ∀ y : Ft'.curve.total, αt ((CategoryTheory.inv αt) y) = y := by
    intro y
    rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.inv_hom_id]
    rfl
  have hαtinv' : ∀ y : Ft.curve.total, (CategoryTheory.inv αt) (αt y) = y := by
    intro y
    rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
    rfl
  have hαpt : αt (Ft.curve.marking x (IsLocalRing.closedPoint K)) =
      Ft'.curve.marking x (IsLocalRing.closedPoint K) := by
    have h := Scheme.Hom.comp_apply (Ft.curve.marking x) αt (IsLocalRing.closedPoint K)
    rw [hαtmark x] at h
    exact h.symm
  have hmapfun : ⇑Ft.map = ⇑Ft'.map ∘ ⇑αt := by
    funext y
    simp only [Function.comp_apply]
    rw [← Scheme.Hom.comp_apply, hαtmap]
  set rt' : Ft'.curve.total ⟶ Gt.curve.total :=
    pullback.map F'.curve.toBase t G.curve.toBase t ρ' (𝟙 _) (𝟙 _)
      (by simpa using hρ'.symm) (by simp) with hrt'def
  set rt : Ft.curve.total ⟶ Gt.curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t (α ≫ ρ') (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hrtdef
  have hαtexp : αt = pullback.map F.curve.toBase t F'.curve.toBase t α (𝟙 _) (𝟙 _)
      (by simp [hαbase]) (by simp) := by
    rw [hαtdef, hαtPdef, PrestableMap.pullbackMap_curve,
      PointedPrestableFamily.pullbackMap_hom, hαPdef]
  have hr : rt = αt ≫ rt' := by
    have hr1 : rt = pullback.map F.curve.toBase t G.curve.toBase t (α ≫ ρ')
        (𝟙 _ ≫ 𝟙 _) (𝟙 _ ≫ 𝟙 _) (by simp [hαbase, hρ']) (by simp) := by
      rw [hrtdef]
      congr 1 <;> simp
    rw [hr1, hαtexp, hrt'def]
    exact (CategoryTheory.Limits.pullback.map_comp (f := F.curve.toBase) (g := t)
      (f' := F'.curve.toBase) (g' := t) (f'' := G.curve.toBase) (g'' := t)
      α ρ' (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) (by simp [hαbase]) (by simp)
      (by simpa using hρ'.symm) (by simp)).symm
  have hIsoIff : IsIso rt ↔ IsIso rt' := by
    rw [hr]
    constructor
    · intro h
      haveI := h
      have h2 : IsIso ((CategoryTheory.inv αt) ≫ αt ≫ rt') := inferInstance
      simpa [Category.assoc] using h2
    · intro h
      haveI := h
      infer_instance
  have hgen_eq : ∀ {E : Set Ft.curve.total} {E' : Set Ft'.curve.total}
      (hE : E ∈ irreducibleComponents Ft.curve.total)
      (hE' : E' ∈ irreducibleComponents Ft'.curve.total) (hEE' : αt '' E = E'),
      αt hE.1.genericPoint = hE'.1.genericPoint := by
    intro E E' hE hE' hEE'
    refine IsGenericPoint.eq (S := E') ?_ ?_
    · rw [isGenericPoint_def, ← hEE']
      have hclη : closure ({hE.1.genericPoint} : Set Ft.curve.total) = E :=
        isGenericPoint_def.1
          (hE.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hE))
      have hcl : closure ({αt hE.1.genericPoint} : Set Ft'.curve.total) =
          αt '' closure ({hE.1.genericPoint} : Set Ft.curve.total) := by
        have h := (Scheme.homeoOfIso eIso).image_closure
          ({hE.1.genericPoint} : Set Ft.curve.total)
        simpa [Scheme.homeoOfIso_apply, heIso] using h.symm
      rw [hcl, hclη]
    · exact hE'.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hE')
  have hpre : ∀ (E' : Set Ft'.curve.total) (hE' : Ft'.IsContractedComponent E'),
      {Ft'.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E' →
      specialPointCount Ft'.curve hE'.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ (hE : Ft.IsContractedComponent (αt ⁻¹' E')),
        {Ft.curve.marking x (IsLocalRing.closedPoint K)} ⊆ αt ⁻¹' E' ∧
        specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3 := by
    intro E' hE' hmark' hcount'
    have hirr' := hE'.mem_irreducibleComponents
    have hirr : αt ⁻¹' E' ∈ irreducibleComponents Ft.curve.total := by
      have h := Stacks.Homeomorph.image_mem_irreducibleComponents
        (Scheme.homeoOfIso eIso.symm) hirr'
      have himgEq : ⇑(Scheme.homeoOfIso eIso.symm) '' E' = αt ⁻¹' E' := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage, Scheme.coe_homeoOfIso_symm]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [show eIso.inv z = (CategoryTheory.inv αt) z from rfl, hαtinv z]
          exact hz
        · intro hy
          exact ⟨αt y, hy, by
            rw [show eIso.inv (αt y) = (CategoryTheory.inv αt) (αt y) from rfl,
              hαtinv' y]⟩
      rwa [himgEq] at h
    have hsub : (Ft.map '' (αt ⁻¹' E')).Subsingleton := by
      have heq : Ft.map '' (αt ⁻¹' E') = Ft'.map '' E' := by
        rw [hmapfun, Set.image_comp, Set.image_preimage_eq _ hαtsurj]
      rw [heq]
      exact hE'.subsingleton_image
    have hE : Ft.IsContractedComponent (αt ⁻¹' E') :=
      (PrestableMap.isContractedComponent_iff Ft).2 ⟨hirr, hsub⟩
    refine ⟨hE, ?_, ?_⟩
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      show αt (Ft.curve.marking x (IsLocalRing.closedPoint K)) ∈ E'
      rw [hαpt]
      exact hmark' rfl
    · have hgen := hgen_eq hE.mem_irreducibleComponents hirr'
        (Set.image_preimage_eq _ hαtsurj)
      have hcount := specialPointCount_eq_of_iso αt hαtbase hαtmark
        hE.mem_irreducibleComponents.1.genericPoint
      rw [hcount, hgen]
      exact hcount'
  have himg : ∀ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
      {Ft.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E →
      specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ (hE' : Ft'.IsContractedComponent (αt '' E)),
        {Ft'.curve.marking x (IsLocalRing.closedPoint K)} ⊆ αt '' E ∧
        specialPointCount Ft'.curve hE'.mem_irreducibleComponents.1.genericPoint = 3 := by
    intro E hE hmark hcount
    have hirr := hE.mem_irreducibleComponents
    have hirr' : αt '' E ∈ irreducibleComponents Ft'.curve.total := by
      have h := Stacks.Homeomorph.image_mem_irreducibleComponents
        (Scheme.homeoOfIso eIso) hirr
      simpa [Scheme.homeoOfIso_apply, heIso] using h
    have hsub : (Ft'.map '' (αt '' E)).Subsingleton := by
      have heq : Ft'.map '' (αt '' E) = Ft.map '' E := by
        rw [← Set.image_comp, ← hmapfun]
      rw [heq]
      exact hE.subsingleton_image
    have hE' : Ft'.IsContractedComponent (αt '' E) :=
      (PrestableMap.isContractedComponent_iff Ft').2 ⟨hirr', hsub⟩
    refine ⟨hE', ?_, ?_⟩
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [← hαpt]
      exact ⟨Ft.curve.marking x (IsLocalRing.closedPoint K), hmark rfl, rfl⟩
    · have hgen := hgen_eq hirr hE'.mem_irreducibleComponents rfl
      have hcount' := specialPointCount_eq_of_iso αt hαtbase hαtmark
        hE.mem_irreducibleComponents.1.genericPoint
      rw [hgen] at hcount'
      rw [hcount'] at hcount
      exact hcount
  have hexc : (∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
        {Ft.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E ∧
        specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3) ↔
      (∃ (E' : Set Ft'.curve.total) (hE' : Ft'.IsContractedComponent E'),
        {Ft'.curve.marking x (IsLocalRing.closedPoint K)} ⊆ E' ∧
        specialPointCount Ft'.curve hE'.mem_irreducibleComponents.1.genericPoint = 3) := by
    constructor
    · rintro ⟨E, hE, hm, hc⟩
      obtain ⟨hE', hm', hc'⟩ := himg E hE hm hc
      exact ⟨αt '' E, hE', hm', hc'⟩
    · rintro ⟨E', hE', hm', hc'⟩
      obtain ⟨hE, hm, hc⟩ := hpre E' hE' hm' hc'
      exact ⟨αt ⁻¹' E', hE, hm, hc⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hf1 with h | h
    · left
      exact hIsoIff.2 h
    · right
      obtain ⟨E', hE', hm', hc'⟩ := h
      obtain ⟨hE, hm, hc⟩ := hpre E' hE' hm' hc'
      exact ⟨αt ⁻¹' E', hE, hm, hc⟩
  · rw [hIsoIff]
    exact hexc.trans hf2
  · intro E hE hm hc
    obtain ⟨hE', hm', hc'⟩ := himg E hE hm hc
    obtain ⟨p, hp, hpreImg, hsubImg, hisoImg⟩ := hf3 (αt '' E) hE' hm' hc'
    refine ⟨p, hp, ?_, ?_, ?_⟩
    · have hfun : ⇑rt = ⇑rt' ∘ ⇑αt := by
        funext y
        simp only [Function.comp_apply]
        rw [hr, Scheme.Hom.comp_apply]
      have h1 : rt ⁻¹' {p} = αt ⁻¹' (rt' ⁻¹' {p}) := by
        ext y
        simp [hfun]
      rw [h1, hpreImg, Set.preimage_image_eq _ hαtinj]
    · have hfun : ⇑rt = ⇑rt' ∘ ⇑αt := by
        funext y
        simp only [Function.comp_apply]
        rw [hr, Scheme.Hom.comp_apply]
      rw [hfun, Set.image_comp]
      exact hsubImg
    · set U : Gt.curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩ with hUdef
      show IsIso (pullback.snd rt U.ι)
      have hisoImg' : IsIso (pullback.snd rt' U.ι) := hisoImg
      have hsnd : pullback.snd rt U.ι =
          pullback.map rt U.ι rt' U.ι αt (𝟙 _) (𝟙 _)
            (by simpa using hr) (by simp) ≫ pullback.snd rt' U.ι := by
        rw [Stacks.CategoryTheory.Limits.pullback_map_comp_snd, Category.comp_id]
      rw [hsnd]
      haveI := hisoImg'
      infer_instance

/-- On every geometric fibre, a forgotten-mark fibre contraction is surjective on points:
it is an isomorphism, or it is an isomorphism over the complement of one closed point
whose preimage is the exceptional component, which contains the forgotten marking. -/
theorem IsForgottenMarkFiberContraction.pullback_surjective {V S : Scheme.{u}} {q : V ⟶ S}
    {n m : ℕ}
    (F : PrestableMap q n) (G : PrestableMap q m) (x : Fin n)
    (ρ : F.curve.total ⟶ G.curve.total) (hρ : ρ ≫ G.curve.toBase = F.curve.toBase)
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    Function.Surjective (pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp)) := by
  set r : (F.pullback t).curve.total ⟶ (G.pullback t).curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp) with hrdef
  obtain ⟨hcases, -, hthird⟩ := hfiber K t
  rcases hcases with hiso | hexc
  · haveI : IsIso r := hiso
    intro w
    refine ⟨(CategoryTheory.inv r) w, ?_⟩
    have h : ((CategoryTheory.inv r) ≫ r) w = w := by
      rw [CategoryTheory.IsIso.inv_hom_id]
      rfl
    simp only [Scheme.Hom.comp_apply] at h
    exact h
  · obtain ⟨E, hE, hmark, hsp⟩ := hexc
    obtain ⟨p, hp, hpre, -, hisoU⟩ := hthird E hE hmark hsp
    intro w
    by_cases hw : w = p
    · refine ⟨(F.pullback t).curve.marking x (IsLocalRing.closedPoint K), ?_⟩
      have hm : (F.pullback t).curve.marking x (IsLocalRing.closedPoint K) ∈ E :=
        Set.singleton_subset_iff.mp hmark
      rw [← hpre] at hm
      rw [hw]
      exact Set.mem_singleton_iff.mp hm
    · set U : (G.pullback t).curve.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩ with hUdef
      haveI : IsIso (pullback.snd r U.ι) := hisoU
      have hwU : w ∈ ({p}ᶜ : Set (G.pullback t).curve.total) :=
        Set.mem_compl_singleton_iff.mpr hw
      obtain ⟨q, hq⟩ : ∃ q, pullback.snd r U.ι q = ⟨w, hwU⟩ := by
        refine ⟨(CategoryTheory.inv (pullback.snd r U.ι)) ⟨w, hwU⟩, ?_⟩
        have h : (((CategoryTheory.inv (pullback.snd r U.ι)) ≫ pullback.snd r U.ι))
            ⟨w, hwU⟩ = ⟨w, hwU⟩ := by
          rw [CategoryTheory.IsIso.inv_hom_id]
          rfl
        simp only [Scheme.Hom.comp_apply] at h
        exact h
      refine ⟨pullback.fst r U.ι q, ?_⟩
      have h1 : (pullback.fst r U.ι ≫ r) q = (pullback.snd r U.ι ≫ U.ι) q := by
        rw [Limits.pullback.condition]
      simp only [Scheme.Hom.comp_apply] at h1
      rw [hq] at h1
      exact h1

/-- On every geometric fibre, the base change of a forgotten-mark fibre contraction is
scheme-theoretically dominant. -/
theorem IsForgottenMarkFiberContraction.pullback_isSchemeTheoreticallyDominant
    {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    (F : PrestableMap q n) (G : PrestableMap q m) (x : Fin n)
    (ρ : F.curve.total ⟶ G.curve.total) (hρ : ρ ≫ G.curve.toBase = F.curve.toBase)
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S) :
    AlgebraicGeometry.IsSchemeTheoreticallyDominant
      (pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp)) := by
  have hsurj := IsForgottenMarkFiberContraction.pullback_surjective F G x ρ hρ hfiber K t
  haveI : AlgebraicGeometry.Surjective
      (pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp)) := ⟨hsurj⟩
  haveI : AlgebraicGeometry.IsDominant
      (pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
        (by simpa using hρ.symm) (by simp)) :=
    ⟨by
      rw [denseRange_iff_closure_range, hsurj.range_eq, closure_univ]⟩
  haveI : AlgebraicGeometry.IsReduced (Limits.pullback G.curve.toBase t) :=
    AtWorstNodalOfRelativeDimensionOne.isReduced
      (inferInstance : PrestableFamily (G.pullback t).curve.toBase).atWorstNodalOfRelativeDimensionOne
  exact AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_isDominant _

end HodgeAtoms
