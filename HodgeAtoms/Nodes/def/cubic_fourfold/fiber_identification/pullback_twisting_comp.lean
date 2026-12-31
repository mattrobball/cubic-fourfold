module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let `f : 𝒜 → ℬ`, `g : ℬ → 𝒞` and `h = g ∘ f` be graded ring homomorphisms inducing morphisms
on `Proj`. The comparison `(Proj h)^* O(n) ⟶ O(n)` is the comparison for `f`, pulled back along
`Proj g`, followed by the comparison for `g`, after the canonical identification
`(Proj h)^* = (Proj g)^* (Proj f)^*`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.pullback_twisting_comp"]
theorem pullbackTwistingSheafMap_eq_of_comp
    {A B C σ τ ρ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    [CommRing C] [SetLike ρ C] [AddSubgroupClass ρ C]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ρ}
    [GradedRing 𝒜] [instB : GradedRing ℬ] [instC : GradedRing 𝒞]
    (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    (g : ℬ →+*ᵍ 𝒞) (hg : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant ℬ).map g)
    (h : 𝒜 →+*ᵍ 𝒞) (hh : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant 𝒜).map h)
    (hfg : h = g.comp f) (p : Proj 𝒞 ⟶ Proj ℬ) (hp : Proj.map g hg = p)
    (jh : Proj 𝒞 ⟶ Proj 𝒜) (jf : Proj ℬ ⟶ Proj 𝒜)
    (hjh : Proj.map h hh = jh) (hjf : Proj.map f hf = jf)
    (hpm : p ≫ jf = jh) (n : ℤ)
    (δh : (Scheme.Modules.pullback jh).obj (Proj.twistingSheaf 𝒜 n) ⟶ Proj.twistingSheaf 𝒞 n)
    (δf : (Scheme.Modules.pullback jf).obj (Proj.twistingSheaf 𝒜 n) ⟶ Proj.twistingSheaf ℬ n)
    (hδh : HEq δh (Proj.pullbackTwistingSheafMap h hh n))
    (hδf : HEq δf (Proj.pullbackTwistingSheafMap f hf n)) :
    δh =
      (Scheme.Modules.pullbackCongr hpm.symm).hom.app (Proj.twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullbackComp p jf).inv.app (Proj.twistingSheaf 𝒜 n) ≫
        (Scheme.Modules.pullback p).map δf ≫
        (Scheme.Modules.pullbackCongr hp.symm).hom.app (Proj.twistingSheaf ℬ n) ≫
        Proj.pullbackTwistingSheafMap g hg n := by
  subst hjh hjf
  obtain rfl := eq_of_heq hδh
  obtain rfl := eq_of_heq hδf
  have aux : ∀ {X Y Z : Scheme.{u}} (a : X ⟶ Y) (c : Y ⟶ Z) (m : X ⟶ Z) (hm : m = a ≫ c)
      (O : Z.Modules) (P : Y.Modules) (Q : X.Modules)
      (δc : (Scheme.Modules.pullback c).obj O ⟶ P)
      (δa : (Scheme.Modules.pullback a).obj P ⟶ Q)
      (δm : (Scheme.Modules.pullback m).obj O ⟶ Q),
      ((Scheme.Modules.pullbackPushforwardAdjunction m).unit.app O ≫
          (Scheme.Modules.pushforward m).map δm) ≫
          (Scheme.Modules.pushforwardCongr hm).hom.app Q =
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app O ≫
          (Scheme.Modules.pushforward c).map δc) ≫
          (Scheme.Modules.pushforward c).map
            ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app P ≫
              (Scheme.Modules.pushforward a).map δa) ≫
            (Scheme.Modules.pushforwardComp a c).hom.app Q →
      δm = (Scheme.Modules.pullbackCongr hm).hom.app O ≫
        (Scheme.Modules.pullbackComp a c).inv.app O ≫
        (Scheme.Modules.pullback a).map δc ≫ δa := by
    intro X Y Z a c m hm O P Q δc δa δm hkey
    subst hm
    have hc : (Scheme.Modules.pushforwardCongr (rfl : a ≫ c = a ≫ c)).hom.app Q = 𝟙 _ := by
      ext U s : 3
      simp only [Scheme.Modules.pushforwardCongr_hom_app_app, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
      rfl
    have hp : (Scheme.Modules.pullbackCongr (rfl : a ≫ c = a ≫ c)).hom.app O = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [hc, Category.comp_id] at hkey
    rw [hp, Category.id_comp]
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ c)).homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, hkey]
    have hunit : (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
          ((Scheme.Modules.pullback c).obj O) ≫
        (Scheme.Modules.pushforward a).map ((Scheme.Modules.pullback a).map δc) =
        δc ≫ (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app P :=
      ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.naturality δc).symm
    have hmid : (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
          ((Scheme.Modules.pullback c).obj O) ≫
        (Scheme.Modules.pushforward a).map ((Scheme.Modules.pullback a).map δc ≫ δa) =
        δc ≫ (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app P ≫
          (Scheme.Modules.pushforward a).map δa := by
      rw [Functor.map_comp, ← Category.assoc, hunit, Category.assoc]
    have hnat : (Scheme.Modules.pushforwardComp a c).hom.app
          ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback c).obj O)) ≫
        (Scheme.Modules.pushforward (a ≫ c)).map ((Scheme.Modules.pullback a).map δc ≫ δa) =
        (Scheme.Modules.pushforward c).map
            ((Scheme.Modules.pushforward a).map ((Scheme.Modules.pullback a).map δc ≫ δa)) ≫
          (Scheme.Modules.pushforwardComp a c).hom.app Q :=
      ((Scheme.Modules.pushforwardComp a c).hom.naturality _).symm
    have hR : (Scheme.Modules.pullbackPushforwardAdjunction (a ≫ c)).unit.app O ≫
        (Scheme.Modules.pushforward (a ≫ c)).map
          ((Scheme.Modules.pullbackComp a c).inv.app O ≫
            (Scheme.Modules.pullback a).map δc ≫ δa) =
        (Scheme.Modules.pullbackPushforwardAdjunction c).unit.app O ≫
          (Scheme.Modules.pushforward c).map
            ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
              ((Scheme.Modules.pullback c).obj O)) ≫
          (Scheme.Modules.pushforwardComp a c).hom.app
            ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback c).obj O)) ≫
          (Scheme.Modules.pushforward (a ≫ c)).map
            ((Scheme.Modules.pullback a).map δc ≫ δa) := by
      rw [Functor.map_comp (self := Scheme.Modules.pushforward (a ≫ c))
          (f := (Scheme.Modules.pullbackComp a c).inv.app O)]
      have hu := congrArg (fun t => t ≫ (Scheme.Modules.pushforward (a ≫ c)).map
        ((Scheme.Modules.pullback a).map δc ≫ δa))
        (Scheme.Modules.unit_comp_pushforward_map_pullbackComp_inv_app a c O)
      simp only [Category.assoc] at hu
      exact hu
    rw [hR, hnat, ← Functor.map_comp_assoc, hmid]
    simp only [Functor.map_comp, Category.assoc]
  subst hp
  have hrfl : (Scheme.Modules.pullbackCongr (rfl : Proj.map g hg = Proj.map g hg)).hom.app
      (Proj.twistingSheaf ℬ n) = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [hrfl, Category.id_comp]
  subst hfg
  apply aux
  rw [Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap,
    Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap,
    Proj.unit_app_comp_pushforward_map_pullbackTwistingSheafMap]
  exact Proj.twistingSheafMap_comp f hf g hg n

end HodgeAtoms
