module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

universe v w

/-- Chase in an abelian category: a map to `Fr` that dies in the cokernel of `f` is, after an
epimorphism, a sum of a map through `t` and a map through the kernel of `a`. -/
theorem refine_cokernel_chase {𝒜 : Type w} [Category.{v} 𝒜] [Abelian 𝒜] {Fr G F Y K : 𝒜}
    (a : Fr ⟶ G) (f : F ⟶ G) (b : Y ⟶ F) [Epi b] (t : Y ⟶ Fr) (ht : t ≫ a = b ≫ f)
    (r : K ⟶ kernel a) [Epi r] {A : 𝒜} (x : A ⟶ Fr) (hx : x ≫ a ≫ cokernel.π f = 0) :
    ∃ (A' : 𝒜) (e : A' ⟶ A) (_ : Epi e) (y : A' ⟶ Y) (z : A' ⟶ K),
      e ≫ x = y ≫ t + z ≫ r ≫ kernel.ι a := by
  have hex : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)
  obtain ⟨A₁, e₁, _, w, hw⟩ :=
    (ShortComplex.exact_iff_exact_up_to_refinements _).1 hex (x ≫ a) (by simpa using hx)
  obtain ⟨A₂, e₂, _, y, hy⟩ := surjective_up_to_refinements_of_epi b w
  dsimp at hw
  have h0 : (e₂ ≫ e₁ ≫ x - y ≫ t) ≫ a = 0 := by
    simp only [Preadditive.sub_comp, Category.assoc, ht]
    rw [hw, ← Category.assoc e₂, hy]
    simp
  obtain ⟨A₃, e₃, _, z, hz⟩ := surjective_up_to_refinements_of_epi r (kernel.lift a _ h0)
  refine ⟨A₃, e₃ ≫ e₂ ≫ e₁, inferInstance, e₃ ≫ y, z, ?_⟩
  have h1 := congrArg (· ≫ kernel.ι a) hz
  simp only [Category.assoc, kernel.lift_ι, Preadditive.comp_sub] at h1
  simp only [Category.assoc]
  rw [sub_eq_iff_eq_add] at h1
  rw [h1]
  abel

open SheafOfModules

section

universe u₁ v₁ u

/-- Evaluating `freeMap f ≫ g` on a generator evaluates `g` on the image generator. -/
theorem freeHomEquiv_freeMap_comp {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {I K : Type u} {M : SheafOfModules.{u} R} (f : I → K)
    (g : free (R := R) K ⟶ M) (i : I) :
    M.freeHomEquiv (freeMap f ≫ g) i = M.freeHomEquiv g (f i) := by
  rw [freeHomEquiv_comp_apply, freeHomEquiv_freeMap]
  rfl

/-- Two maps out of a free module on `I ⊕ K` agree when they agree on both summands. -/
theorem free_sum_hom_ext {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {I K : Type u} {M : SheafOfModules.{u} R}
    {g h : free (R := R) (I ⊕ K) ⟶ M}
    (h₁ : freeMap Sum.inl ≫ g = freeMap Sum.inl ≫ h)
    (h₂ : freeMap Sum.inr ≫ g = freeMap Sum.inr ≫ h) : g = h := by
  apply M.freeHomEquiv.injective
  funext i
  rcases i with i | i
  · have := congrFun (congrArg M.freeHomEquiv h₁) i
    rwa [freeHomEquiv_freeMap_comp, freeHomEquiv_freeMap_comp] at this
  · have := congrFun (congrArg M.freeHomEquiv h₂) i
    rwa [freeHomEquiv_freeMap_comp, freeHomEquiv_freeMap_comp] at this

end

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- A free sheaf of modules has a global presentation. -/
theorem nonempty_presentation_free (I : Type v) : Nonempty (free (R := R) I).Presentation :=
  ⟨presentationOfIsCokernelFree (ι := PEmpty) (σ := I) 0 (𝟙 _) (by simp)
    (CokernelCofork.IsColimit.ofId _ rfl)⟩

/-- Cokernels of maps between globally presented modules are globally presented, given that
kernels of such maps are globally presented and that sections lift along an epimorphism with
globally presented kernel. -/
theorem nonempty_presentation_cokernel
    (hKer : ∀ {P Q : SheafOfModules.{v} R} (f : P ⟶ Q), Nonempty P.Presentation →
      Nonempty Q.Presentation → Nonempty (kernel f).Presentation)
    (hLift : ∀ {P Q : SheafOfModules.{v} R} (p : P ⟶ Q) [Epi p],
      Nonempty (kernel p).Presentation → ∀ s : Q.sections, ∃ t, sectionsMap p t = s)
    {F G : SheafOfModules.{v} R} (f : F ⟶ G) (hF : Nonempty F.Presentation)
    (hG : Nonempty G.Presentation) : Nonempty (cokernel f).Presentation := by
  obtain ⟨PF⟩ := hF
  obtain ⟨PG⟩ := hG
  let a := PG.generators.π
  have hK := hKer a (nonempty_presentation_free _) ⟨PG⟩
  choose l hl using fun i => hLift a hK (sectionsMap f (PF.generators.s i))
  let t : free PF.generators.I ⟶ free PG.generators.I := (freeHomEquiv _).symm l
  have ht : t ≫ a = PF.generators.π ≫ f := by
    apply G.freeHomEquiv.injective
    funext i
    rw [freeHomEquiv_comp_apply, freeHomEquiv_comp_apply]
    simp only [t, Equiv.apply_symm_apply, hl]
  let m : free (R := R) (PF.generators.I ⊕ PG.relations.I) ⟶ free PG.generators.I :=
    (freeHomEquiv _).symm (Sum.elim l fun j => sectionsMap (kernel.ι a) (PG.relations.s j))
  have hm₁ : freeMap Sum.inl ≫ m = t := by
    apply (free PG.generators.I).freeHomEquiv.injective
    funext i
    rw [freeHomEquiv_freeMap_comp]
    simp [m, t]
  have hm₂ : freeMap Sum.inr ≫ m = PG.relations.π ≫ kernel.ι a := by
    apply (free PG.generators.I).freeHomEquiv.injective
    funext j
    rw [freeHomEquiv_freeMap_comp, freeHomEquiv_comp_apply]
    simp [m]
  have hzero : m ≫ a ≫ cokernel.π f = 0 := by
    apply free_sum_hom_ext
    · rw [← Category.assoc, hm₁, ← Category.assoc, ht]; simp
    · rw [← Category.assoc, hm₂]; simp
  let S := ShortComplex.mk m (a ≫ cokernel.π f) hzero
  have hS : S.Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    obtain ⟨A', e, he, y, z, hyz⟩ :=
      refine_cokernel_chase a f PF.generators.π t ht PG.relations.π x hx
    refine ⟨A', e, he, y ≫ freeMap Sum.inl + z ≫ freeMap Sum.inr, ?_⟩
    simp only [S, Preadditive.add_comp, Category.assoc, hm₁, hm₂]
    exact hyz
  have : Epi S.g := by dsimp [S]; infer_instance
  exact ⟨presentationOfIsCokernelFree m (a ≫ cokernel.π f) hzero hS.gIsCokernel⟩

/-- The middle term of a short exact sequence of globally presented modules is globally
presented, given the same two inputs. -/
theorem nonempty_presentation_extension
    (hKer : ∀ {P Q : SheafOfModules.{v} R} (f : P ⟶ Q), Nonempty P.Presentation →
      Nonempty Q.Presentation → Nonempty (kernel f).Presentation)
    (hLift : ∀ {P Q : SheafOfModules.{v} R} (p : P ⟶ Q) [Epi p],
      Nonempty (kernel p).Presentation → ∀ s : Q.sections, ∃ t, sectionsMap p t = s)
    {S : ShortComplex (SheafOfModules.{v} R)} (hS : S.ShortExact)
    (h₁ : Nonempty S.X₁.Presentation) (h₃ : Nonempty S.X₃.Presentation) :
    Nonempty S.X₂.Presentation := by
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨P₃⟩ := h₃
  let a := P₃.generators.π
  have hfree := nonempty_presentation_free (R := R) P₃.generators.I
  have hK : Nonempty (kernel a).Presentation := hKer a hfree ⟨P₃⟩
  have hKg : Nonempty (kernel S.g).Presentation := by
    obtain ⟨P₁⟩ := h₁
    exact ⟨P₁.ofIsIso (hS.exact.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)).hom⟩
  choose l hl using fun i => hLift S.g hKg (P₃.generators.s i)
  let h : free P₃.generators.I ⟶ S.X₂ := (freeHomEquiv _).symm l
  have hh : h ≫ S.g = a := by
    apply S.X₃.freeHomEquiv.injective
    funext i
    rw [freeHomEquiv_comp_apply]
    simp only [h, a, Equiv.apply_symm_apply, hl]
  let d : kernel a ⟶ S.X₁ := hS.exact.lift (kernel.ι a ≫ h) (by simp [hh])
  have hd : d ≫ S.f = kernel.ι a ≫ h := hS.exact.lift_f _ _
  let ψ : kernel a ⟶ S.X₁ ⊞ free P₃.generators.I := biprod.lift (-d) (kernel.ι a)
  let φ : S.X₁ ⊞ free P₃.generators.I ⟶ S.X₂ := biprod.desc S.f h
  have hψφ : ψ ≫ φ = 0 := by
    simp [ψ, φ, biprod.lift_desc, hd]
  have hφx {A : SheafOfModules.{v} R} (x : A ⟶ S.X₁ ⊞ free P₃.generators.I) :
      x ≫ φ = (x ≫ biprod.fst) ≫ S.f + (x ≫ biprod.snd) ≫ h := by
    have hdesc : φ = biprod.fst ≫ S.f + biprod.snd ≫ h := by
      apply biprod.hom_ext' <;> simp [φ]
    rw [hdesc, Preadditive.comp_add]
    simp only [Category.assoc]
  let T := ShortComplex.mk ψ φ hψφ
  have hT : T.Exact := by
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A x hx
    dsimp [T] at x hx
    have hx₂ : (x ≫ biprod.snd) ≫ a = 0 := by
      have h0 := congrArg (· ≫ S.g) hx
      have hx' := hφx x
      simp only [hx', Preadditive.add_comp, Category.assoc, S.zero, hh, zero_comp] at h0
      simpa using h0
    let w := kernel.lift a (x ≫ biprod.snd) hx₂
    have hw : w ≫ kernel.ι a = x ≫ biprod.snd := kernel.lift_ι _ _ _
    have hx₁ : x ≫ biprod.fst = -(w ≫ d) := by
      rw [← cancel_mono S.f]
      have hx' := hφx x
      rw [hx] at hx'
      simp only [Preadditive.neg_comp, Category.assoc, hd]
      rw [← Category.assoc w, hw]
      exact eq_neg_of_add_eq_zero_left hx'.symm
    refine ⟨A, 𝟙 A, inferInstance, w, ?_⟩
    dsimp [T]
    apply biprod.hom_ext
    · simp [ψ, hx₁]
    · simp [ψ, hw]
  have hφ : Epi φ := by
    rw [epi_iff_surjective_up_to_refinements]
    intro A y
    obtain ⟨A₁, e₁, _, z, hz⟩ := surjective_up_to_refinements_of_epi a (y ≫ S.g)
    have h0 : (e₁ ≫ y - z ≫ h) ≫ S.g = 0 := by
      simp [Preadditive.sub_comp, hh, hz]
    obtain ⟨A₂, e₂, _, w, hw⟩ :=
      (ShortComplex.exact_iff_exact_up_to_refinements _).1 hS.exact _ h0
    refine ⟨A₂, e₂ ≫ e₁, inferInstance, biprod.lift w (e₂ ≫ z), ?_⟩
    simp only [Preadditive.comp_sub] at hw
    simp only [φ, biprod.lift_desc, Category.assoc]
    rw [sub_eq_iff_eq_add] at hw
    rw [hw]
  have : Epi T.g := hφ
  obtain ⟨Pc⟩ := nonempty_presentation_cokernel hKer hLift ψ hK ⟨(_root_.SheafOfModules.Presentation.biprod h₁.some) hfree.some⟩
  exact ⟨Pc.ofIsIso ((colimit.isColimit _).coconePointUniqueUpToIso hT.gIsCokernel).hom⟩

/-- On a site with a terminal object, a globally presented module is quasi-coherent. -/
theorem isQuasicoherent_of_presentation.{u, u₁, v₁} {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {T : C} (hT : IsTerminal T) {M : SheafOfModules.{u} R} (P : M.Presentation) :
    M.IsQuasicoherent := by
  have : (Over.forget T).IsEquivalence := (Over.equivalenceOfIsTerminal hT).isEquivalence_functor
  let q : QuasicoherentData.{0} M :=
    { I := PUnit.{1}
      X := fun _ => T
      coversTop := fun Y => J.covering_of_eq_top (by
        ext W g
        simpa using ⟨PUnit.unit, ⟨hT.from W⟩⟩)
      presentation := fun _ => P.map (pushforward (𝟙 (R.over T))) (by rfl) }
  exact q.isQuasicoherent

end HodgeAtoms.Stack
