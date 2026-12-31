module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Stack.SquareCocone

public section

open CategoryTheory Limits
open Stacks.CategoryTheory

namespace HodgeAtoms

universe w v₁ v₂ u₁ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {p : 𝒳 ⥤ 𝒞} {J : GrothendieckTopology 𝒞}

/-- Extension of an object of a stack in groupoids along a morphism `i : V₀ ⟶ V`, from local
extensions. Morphisms are supposed to be determined by their restriction along base changes of `i`.
Given an object `x₀` over `V₀`, a covering family `e k : V₁ k ⟶ V`, objects `z k` over `V₁ k` whose
restrictions to `V₀ ×_V V₁ k` are identified with those of `x₀`, and an identification of `z k` and
`z l` over `V₁ k ×_V V₁ l` compatible with these, there is an object `x` over `V` with a morphism
`x₀ ⟶ x` over `i` inducing the given identifications. No cocycle condition is needed. -/
theorem exists_glue_along_of_local
    (hp : Functor.IsStackInGroupoids.{w} p J) [HasPullbacks 𝒞]
    {V₀ V : 𝒞} (i : V₀ ⟶ V)
    (hfaith : ∀ {W₀ W X : 𝒞} (j : W₀ ⟶ W) (g : W ⟶ V) (h : W₀ ⟶ V₀), IsPullback j h g i →
      ∀ (f : W ⟶ X) {r₀ r x : 𝒳} (n : r₀ ⟶ r) (m₁ m₂ : r ⟶ x),
        p.IsHomLift j n → p.IsHomLift f m₁ → p.IsHomLift f m₂ → n ≫ m₁ = n ≫ m₂ → m₁ = m₂)
    {I : Type w} {V₁ : I → 𝒞} (e : ∀ k, V₁ k ⟶ V) (he : Sieve.ofArrows V₁ e ∈ J V)
    {x₀ : 𝒳} (hx₀ : p.obj x₀ = V₀)
    {z z₀ : I → 𝒳} (hz : ∀ k, p.obj (z k) = V₁ k)
    (a : ∀ k, z₀ k ⟶ z k) (b : ∀ k, z₀ k ⟶ x₀)
    (ha : ∀ k, p.IsHomLift (pullback.snd i (e k)) (a k))
    (hb : ∀ k, p.IsHomLift (pullback.fst i (e k)) (b k))
    {t : I → I → 𝒳} (ρ : ∀ k l, t k l ⟶ z k) (σ : ∀ k l, t k l ⟶ z l)
    (hρ : ∀ k l, p.IsHomLift (pullback.fst (e k) (e l)) (ρ k l))
    (hσ : ∀ k l, p.IsHomLift (pullback.snd (e k) (e l)) (σ k l))
    (hcomp : ∀ k l {W₀ : 𝒞} (f : W₀ ⟶ V₀) {r₀ : 𝒳} (m : r₀ ⟶ t k l) (u : r₀ ⟶ z₀ k)
      (v : r₀ ⟶ z₀ l), p.IsHomLift f (u ≫ b k) → p.IsHomLift f (v ≫ b l) →
      u ≫ a k = m ≫ ρ k l → v ≫ a l = m ≫ σ k l → u ≫ b k = v ≫ b l) :
    ∃ (x : 𝒳) (ζ : ∀ k, z k ⟶ x) (n : x₀ ⟶ x), p.obj x = V ∧ (∀ k, p.IsHomLift (e k) (ζ k)) ∧
      p.IsHomLift i n ∧ (∀ k, b k ≫ n = a k ≫ ζ k) ∧
      ∀ k l, ρ k l ≫ ζ k = σ k l ≫ ζ l := by
  have hg := hp.isFiberedInGroupoids
  -- factorisation of a morphism to `z k` through `z₀ k`
  have key : ∀ (k : I) {W₀ : 𝒞} (c : W₀ ⟶ V₀) (d : W₀ ⟶ V₁ k) (hcd : c ≫ i = d ≫ e k)
      {r₀ : 𝒳} (m : r₀ ⟶ z k), p.IsHomLift d m →
      ∃ u : r₀ ⟶ z₀ k, p.IsHomLift (pullback.lift c d hcd) u ∧ u ≫ a k = m := by
    intro k W₀ c d hcd r₀ m hm
    have := ha k
    exact ⟨hg.fill (f := pullback.snd i (e k)) (g := pullback.lift c d hcd) (f' := d)
      (by simp) (a k) m, hg.fill_isHomLift _ _ _, hg.fill_fac _ _ _⟩
  have liftb : ∀ (k : I) {W₀ : 𝒞} (c : W₀ ⟶ V₀) (d : W₀ ⟶ V₁ k) (hcd : c ≫ i = d ≫ e k)
      {r₀ : 𝒳} (u : r₀ ⟶ z₀ k), p.IsHomLift (pullback.lift c d hcd) u →
      p.IsHomLift c (u ≫ b k) := by
    intro k W₀ c d hcd r₀ u hu
    have := hb k
    have h : p.IsHomLift (pullback.lift c d hcd ≫ pullback.fst i (e k)) (u ≫ b k) := inferInstance
    rwa [pullback.lift_fst] at h
  have extb : ∀ (k : I) {W₀ : 𝒞} (g : W₀ ⟶ pullback i (e k)) {r₀ : 𝒳} (u u' : r₀ ⟶ z₀ k),
      p.IsHomLift g u → p.IsHomLift g u' → u ≫ b k = u' ≫ b k → u = u' := by
    intro k W₀ g r₀ u u' hu hu' h
    have := hb k
    exact hg.hom_ext (f := pullback.fst i (e k)) g (b k) h
  let s₁₂ : ∀ k l m, pullback (pullback.snd (e k) (e l)) (pullback.fst (e l) (e m)) ⟶
      pullback (e k) (e l) := fun k l m => pullback.fst _ _
  let s₂₃ : ∀ k l m, pullback (pullback.snd (e k) (e l)) (pullback.fst (e l) (e m)) ⟶
      pullback (e l) (e m) := fun k l m => pullback.snd _ _
  have hs : ∀ k l m, (s₁₂ k l m ≫ pullback.fst (e k) (e l)) ≫ e k =
      (s₂₃ k l m ≫ pullback.snd (e l) (e m)) ≫ e m := by
    intro k l m
    have h1 := pullback.condition (f := pullback.snd (e k) (e l)) (g := pullback.fst (e l) (e m))
    calc (s₁₂ k l m ≫ pullback.fst (e k) (e l)) ≫ e k
        = s₁₂ k l m ≫ (pullback.fst (e k) (e l) ≫ e k) := Category.assoc _ _ _
      _ = s₁₂ k l m ≫ (pullback.snd (e k) (e l) ≫ e l) :=
          congrArg (s₁₂ k l m ≫ ·) pullback.condition
      _ = (s₁₂ k l m ≫ pullback.snd (e k) (e l)) ≫ e l := (Category.assoc _ _ _).symm
      _ = (s₂₃ k l m ≫ pullback.fst (e l) (e m)) ≫ e l := congrArg (· ≫ e l) h1
      _ = s₂₃ k l m ≫ (pullback.fst (e l) (e m) ≫ e l) := Category.assoc _ _ _
      _ = s₂₃ k l m ≫ (pullback.snd (e l) (e m) ≫ e m) :=
          congrArg (s₂₃ k l m ≫ ·) pullback.condition
      _ = (s₂₃ k l m ≫ pullback.snd (e l) (e m)) ≫ e m := (Category.assoc _ _ _).symm
  let s₁₃ : ∀ k l m, pullback (pullback.snd (e k) (e l)) (pullback.fst (e l) (e m)) ⟶
      pullback (e k) (e m) := fun k l m =>
    pullback.lift (s₁₂ k l m ≫ pullback.fst _ _) (s₂₃ k l m ≫ pullback.snd _ _) (hs k l m)
  obtain ⟨x, ζ, hx, hζ, hζρ⟩ := hp.exists_glue e he
    (fun k l => pullback.fst (e k) (e l)) (fun k l => pullback.snd (e k) (e l))
    (fun k l => IsPullback.of_hasPullback _ _) s₁₂ s₂₃
    (fun k l m => IsPullback.of_hasPullback _ _) s₁₃
    (fun k l m => pullback.lift_fst _ _ _) (fun k l m => pullback.lift_snd _ _ _)
    hz ρ σ (by
      intro k l m r m₁₂ m₂₃ m₁₃ h₁₂ h₂₃ h₁₃ e₁ e₂
      have := hρ k l
      have := hσ k l
      have := hρ l m
      have := hσ l m
      have := hρ k m
      have := hσ k m
      let g : pullback (pullback.snd (e k) (e l)) (pullback.fst (e l) (e m)) ⟶ V :=
        (s₁₂ k l m ≫ pullback.fst (e k) (e l)) ≫ e k
      let j := pullback.fst g i
      let c := pullback.snd g i
      have hr : p.obj r = pullback (pullback.snd (e k) (e l)) (pullback.fst (e l) (e m)) :=
        IsHomLift.domain_eq p (s₁₂ k l m) m₁₂
      obtain ⟨r₀, n, hn⟩ := hg.exists_lift' j r hr
      have hcg : c ≫ i = j ≫ g := pullback.condition.symm
      have hck : c ≫ i = (j ≫ s₁₂ k l m ≫ pullback.fst (e k) (e l)) ≫ e k := by
        rw [hcg]; simp only [g, Category.assoc]
      have hcl : c ≫ i = (j ≫ s₁₂ k l m ≫ pullback.snd (e k) (e l)) ≫ e l := by
        rw [hck]; simp only [Category.assoc, pullback.condition]
      have hcm : c ≫ i = (j ≫ s₂₃ k l m ≫ pullback.snd (e l) (e m)) ≫ e m := by
        rw [hck, Category.assoc, hs k l m]; simp only [Category.assoc]
      obtain ⟨uk, huk, euk⟩ := key k c _ hck (n ≫ m₁₂ ≫ ρ k l) inferInstance
      obtain ⟨ul, hul, eul⟩ := key l c _ hcl (n ≫ m₁₂ ≫ σ k l) inferInstance
      obtain ⟨um, hum, eum⟩ := key m c _ hcm (n ≫ m₂₃ ≫ σ l m) inferInstance
      have h13 : p.IsHomLift (s₂₃ k l m ≫ pullback.snd (e l) (e m)) (m₁₃ ≫ σ k m) := by
        have h : p.IsHomLift (s₁₃ k l m ≫ pullback.snd (e k) (e m)) (m₁₃ ≫ σ k m) := inferInstance
        rwa [show s₁₃ k l m ≫ pullback.snd (e k) (e m) = s₂₃ k l m ≫ pullback.snd (e l) (e m) from
          pullback.lift_snd _ _ _] at h
      obtain ⟨um', hum', eum'⟩ := key m c _ hcm (n ≫ m₁₃ ≫ σ k m) inferInstance
      have hkl : uk ≫ b k = ul ≫ b l := hcomp k l c (n ≫ m₁₂) uk ul
        (liftb _ _ _ _ _ huk) (liftb _ _ _ _ _ hul) (by rw [euk, Category.assoc])
        (by rw [eul, Category.assoc])
      have hlm : ul ≫ b l = um ≫ b m := hcomp l m c (n ≫ m₂₃) ul um
        (liftb _ _ _ _ _ hul) (liftb _ _ _ _ _ hum) (by rw [eul, e₁, Category.assoc])
        (by rw [eum, Category.assoc])
      have hkm : uk ≫ b k = um' ≫ b m := hcomp k m c (n ≫ m₁₃) uk um'
        (liftb _ _ _ _ _ huk) (liftb _ _ _ _ _ hum') (by rw [euk, e₂, Category.assoc])
        (by rw [eum', Category.assoc])
      have hmm : um = um' := extb m _ um um' hum hum' (hlm.symm.trans (hkl.symm.trans hkm))
      refine hfaith j g c (IsPullback.of_hasPullback g i)
        (s₂₃ k l m ≫ pullback.snd (e l) (e m)) n _ _ hn inferInstance h13 ?_
      rw [← eum, ← eum', hmm])
  -- the morphism `x₀ ⟶ x`, glued over the pulled back cover
  have hcov : Sieve.ofArrows (fun k => pullback i (e k)) (fun k => pullback.fst i (e k)) ∈ J V₀ :=
    Functor.ofArrows_pullback_fst_mem i e he
  have hlift : ∀ k, p.IsHomLift (pullback.fst i (e k) ≫ i) (a k ≫ ζ k) := by
    intro k
    have := ha k
    have := hζ k
    rw [pullback.condition]
    infer_instance
  obtain ⟨n, ⟨hn, hbn⟩, -⟩ := hp.existsUnique_hom_of_cover
    (fun k => pullback.fst i (e k)) hcov
    (fun k l => pullback.fst (pullback.fst i (e k)) (pullback.fst i (e l)))
    (fun k l => pullback.snd (pullback.fst i (e k)) (pullback.fst i (e l)))
    (fun k l => IsPullback.of_hasPullback _ _) i hx₀ b hx (fun k => a k ≫ ζ k) (by
      intro k l x₂ r₁ r₂ h₁ h₂ h12
      have := ha k
      have := ha l
      have := hb k
      have := hb l
      have := hρ k l
      have := hσ k l
      let P₁ := pullback.fst (pullback.fst i (e k)) (pullback.fst i (e l))
      let P₂ := pullback.snd (pullback.fst i (e k)) (pullback.fst i (e l))
      have hP : P₁ ≫ pullback.fst i (e k) = P₂ ≫ pullback.fst i (e l) := pullback.condition
      have hw : (P₁ ≫ pullback.snd i (e k)) ≫ e k = (P₂ ≫ pullback.snd i (e l)) ≫ e l := by
        rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
          ← Category.assoc, ← Category.assoc, hP]
      let q := pullback.lift (P₁ ≫ pullback.snd i (e k)) (P₂ ≫ pullback.snd i (e l)) hw
      let m : x₂ ⟶ t k l := hg.fill (f := pullback.fst (e k) (e l)) (g := q)
        (f' := P₁ ≫ pullback.snd i (e k)) (pullback.lift_fst _ _ _).symm (ρ k l) (r₁ ≫ a k)
      have hm : p.IsHomLift q m := hg.fill_isHomLift _ _ _
      have em : m ≫ ρ k l = r₁ ≫ a k := hg.fill_fac _ _ _
      have hmσ : p.IsHomLift (P₂ ≫ pullback.snd i (e l)) (m ≫ σ k l) := by
        have h : p.IsHomLift (q ≫ pullback.snd (e k) (e l)) (m ≫ σ k l) := inferInstance
        rwa [show q ≫ pullback.snd (e k) (e l) = P₂ ≫ pullback.snd i (e l) from
          pullback.lift_snd _ _ _] at h
      have hcd : (P₂ ≫ pullback.fst i (e l)) ≫ i = (P₂ ≫ pullback.snd i (e l)) ≫ e l := by
        rw [Category.assoc, Category.assoc, pullback.condition]
      obtain ⟨v, hv, ev⟩ := key l _ _ hcd (m ≫ σ k l) hmσ
      have hlP : pullback.lift (P₂ ≫ pullback.fst i (e l)) (P₂ ≫ pullback.snd i (e l)) hcd = P₂ := by
        apply pullback.hom_ext <;> simp
      have hu : p.IsHomLift (P₂ ≫ pullback.fst i (e l)) (r₁ ≫ b k) := by
        rw [← hP]; infer_instance
      have h1 : r₁ ≫ b k = v ≫ b l := hcomp k l (P₂ ≫ pullback.fst i (e l)) m r₁ v hu
        (liftb _ _ _ _ _ hv) em.symm ev
      rw [hlP] at hv
      have h2 : v = r₂ := extb l P₂ v r₂ hv h₂ (h1.symm.trans h12)
      calc r₁ ≫ a k ≫ ζ k = m ≫ ρ k l ≫ ζ k := by
            rw [← Category.assoc, ← em, Category.assoc]
        _ = m ≫ σ k l ≫ ζ l := by rw [hζρ]
        _ = r₂ ≫ a l ≫ ζ l := by rw [← Category.assoc, ← ev, h2, Category.assoc])
  exact ⟨x, ζ, n, hx, hζ, hn, hbn, hζρ⟩

end HodgeAtoms
