module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace HodgeAtoms

universe w w' w''

/-- If `F ⊣ G` are exact functors and `e : F(Z) ⟶ A` is an isomorphism, a class `y` out of `A`
vanishes as soon as `G(y)` is killed by the map `Z ⟶ G(A)` adjoint to `e`. -/
theorem ext_eq_zero_of_adjunction {𝒜 𝒯 : Type*} [Category* 𝒜] [Category* 𝒯]
    [Abelian 𝒜] [Abelian 𝒯] [HasExt.{w} 𝒜] [HasExt.{w'} 𝒯]
    {F : 𝒯 ⥤ 𝒜} {G : 𝒜 ⥤ 𝒯} (adj : F ⊣ G) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {Z : 𝒯} {A K : 𝒜} (e : F.obj Z ⟶ A) [IsIso e] {n : ℕ} (y : Ext.{w} A K n)
    (h : (Ext.mk₀ (adj.homEquiv Z A e)).comp (y.mapExactFunctor G) (zero_add n) = 0) :
    y = 0 := by
  have h1 : (Ext.mk₀ (F.map (adj.homEquiv Z A e))).comp (y.mapExactFunctor (G ⋙ F))
      (zero_add n) = 0 := by
    have := congrArg (Ext.mapExactFunctor F) h
    rwa [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_zero,
      ← Ext.comp_mapExactFunctor] at this
  have h2 : (Ext.mk₀ (F.map (adj.homEquiv Z A e))).comp
      ((y.mapExactFunctor (G ⋙ F)).comp (Ext.mk₀ (adj.counit.app K)) (add_zero n))
      (zero_add n) = 0 := by
    rw [← Ext.comp_assoc_of_third_deg_zero, h1, Ext.zero_comp]
  rw [Ext.mapExactFunctor_comp_mk₀_natTransApp y adj.counit, Ext.mk₀_comp_mk₀_assoc,
    Ext.id_mapExactFunctor] at h2
  have he : F.map (adj.homEquiv Z A e) ≫ adj.counit.app A = e :=
    (adj.homEquiv_counit Z A _).symm.trans (Equiv.symm_apply_apply _ e)
  have h3 : (Ext.mk₀ e).comp y (zero_add n) = 0 := by
    rw [← he]; exact h2
  have h4 := congrArg (fun x => (Ext.mk₀ (inv e)).comp x (zero_add n)) h3
  simpa using h4

/-- An extension class which a comparison of exact functors carries to a vanishing class
vanishes.  Let `a`, `b` be exact functors from `𝒜` to `𝒯`, with a natural transformation
`τ : a ⟶ b` whose component at `K` has a retraction, and let `c : 𝒜 ⥤ 𝒢`, `P : 𝒢 ⥤ 𝒯` be exact
functors with a natural transformation `υ : c ⋙ P ⟶ b`.  If the maps `z : R ⟶ a(A)` and
`r ≫ P(g) : R ⟶ P(c(A))` agree after mapping to `b(A)`, and `g` kills the class `c(ξ)`, then
`z` kills the class `a(ξ)`. -/
theorem ext_mapExactFunctor_eq_zero_of_retraction
    {𝒜 𝒯 𝒢 : Type*} [Category* 𝒜] [Category* 𝒯] [Category* 𝒢]
    [Abelian 𝒜] [Abelian 𝒯] [Abelian 𝒢]
    [HasExt.{w} 𝒜] [HasExt.{w'} 𝒯] [HasExt.{w''} 𝒢]
    (a b : 𝒜 ⥤ 𝒯) (c : 𝒜 ⥤ 𝒢) (P : 𝒢 ⥤ 𝒯)
    [a.Additive] [b.Additive] [c.Additive] [P.Additive]
    [PreservesFiniteLimits a] [PreservesFiniteColimits a]
    [PreservesFiniteLimits b] [PreservesFiniteColimits b]
    [PreservesFiniteLimits c] [PreservesFiniteColimits c]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (τ : a ⟶ b) (υ : c ⋙ P ⟶ b) {A K : 𝒜} {n : ℕ} (ξ : Ext.{w} A K n)
    (κ : b.obj K ⟶ a.obj K) (hκ : τ.app K ≫ κ = 𝟙 _)
    {R : 𝒯} {Rg : 𝒢} (z : R ⟶ a.obj A) (g : Rg ⟶ c.obj A) (r : R ⟶ P.obj Rg)
    (hz : z ≫ τ.app A = (r ≫ P.map g) ≫ υ.app A)
    (h : (Ext.mk₀ g).comp (ξ.mapExactFunctor c) (zero_add n) = 0) :
    (Ext.mk₀ z).comp (ξ.mapExactFunctor a) (zero_add n) = 0 := by
  have hP : (Ext.mk₀ (P.map g)).comp (ξ.mapExactFunctor (c ⋙ P)) (zero_add n) = 0 := by
    have := congrArg (Ext.mapExactFunctor P) h
    rwa [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_zero,
      ← Ext.comp_mapExactFunctor] at this
  have hb : (Ext.mk₀ (z ≫ τ.app A)).comp (ξ.mapExactFunctor b) (zero_add n) = 0 := by
    rw [hz, ← Ext.mk₀_comp_mk₀_assoc, ← Ext.mapExactFunctor_comp_mk₀_natTransApp ξ υ,
      ← Ext.mk₀_comp_mk₀_assoc, ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (P.map g)), hP]
    simp
  have ha : ((Ext.mk₀ z).comp (ξ.mapExactFunctor a) (zero_add n)).comp
      (Ext.mk₀ (τ.app K)) (add_zero n) = 0 := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mapExactFunctor_comp_mk₀_natTransApp,
      Ext.mk₀_comp_mk₀_assoc]
    exact hb
  have hc := congrArg (fun x => x.comp (Ext.mk₀ κ) (add_zero n)) ha
  simp only [Ext.zero_comp] at hc
  rwa [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hκ, Ext.comp_mk₀_id] at hc

end HodgeAtoms
