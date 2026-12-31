module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_dvr_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_chart

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Valuation power identity from common-chart data: the intrinsic valuation along
`E` of a pullback equals the `e`-th power of the intrinsic valuation along `D`, where
`e` is the ramification index from `dvrOrdFrac_scaling_of_localHom` applied to the
stalk map. -/
theorem flat_pullback_normalized_divisor_component_vertical_valuation_pow
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole g ψ)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hB : ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
      (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
      (ZU : Scheme.{u}) (jU : ZU ⟶ U) (hcU : AlgebraicGeometry.IsClosedImmersion jU)
      (eU : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack ZU).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver N.source E.W).left p))
      (hcompU : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack ZU).toSchPseudofunctor.obj S),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver N.source E.W).left p).app S).toFunctor.obj
              ((eU.hom.app S).toFunctor.obj φ)).down.as = φ.down.as ≫ jU)
      (zU : ZU) (hgenU : ∃ C ∈ irreducibleComponents ZU, IsGenericPoint zU C)
      (V : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack V) ν.source.X)
      (hqEt : IsRepresentableWith (HoldsViaSome @Etale) q)
      (hqSurj : IsRepresentableWith (HoldsViaSome @Surjective) q)
      (ZV : Scheme.{u}) (jV : ZV ⟶ V) (hcV : AlgebraicGeometry.IsClosedImmersion jV)
      (eV : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack ZV).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver ν.source D.W).left q))
      (hcompV : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack ZV).toSchPseudofunctor.obj S),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver ν.source D.W).left q).app S).toFunctor.obj
              ((eV.hom.app S).toFunctor.obj φ)).down.as = φ.down.as ≫ jV)
      (zV : ZV) (hgenV : ∃ C ∈ irreducibleComponents ZV, IsGenericPoint zV C)
      (hDomU : IsDomain (U.presheaf.stalk (jU zU)))
      (hDVRU : IsDiscreteValuationRing (U.presheaf.stalk (jU zU)))
      (hNoethU : IsNoetherianRing (U.presheaf.stalk (jU zU)))
      (hDimU : Ring.KrullDimLE 1 (U.presheaf.stalk (jU zU)))
      (hDomV : IsDomain (V.presheaf.stalk (jV zV)))
      (hDVRV : IsDiscreteValuationRing (V.presheaf.stalk (jV zV)))
      (hNoethV : IsNoetherianRing (V.presheaf.stalk (jV zV)))
      (hDimV : Ring.KrullDimLE 1 (V.presheaf.stalk (jV zV)))
      (φst : V.presheaf.stalk (jV zV) →+* U.presheaf.stalk (jU zU)) (hφloc : IsLocalHom φst)
      (ϖ : V.presheaf.stalk (jV zV)), Irreducible ϖ ∧ φst ϖ ≠ 0 ∧
      ∀ (F : FractionRing (V.presheaf.stalk (jV zV)) →+*
          FractionRing (U.presheaf.stalk (jU zU))),
        (∀ z : V.presheaf.stalk (jV zV),
          F (algebraMap _ _ z) = algebraMap _ _ (φst z)) →
        ∀ x : substackFunctionField ν.source ν.sourceWhole,
          F (chartRationalPullback Y W ν V q hqEt hqSurj (jV zV) x) =
            chartRationalPullback X Z N U p hpEt hpSurj (jU zU) (ψ x)) :
    ∃ (e : ℕ), e ≠ 0 ∧ ∀ x : substackFunctionField Y W,
      (intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose
          (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom) x) =
        ((intrinsicValuation_existsUnique K Y W k hW ν D hD).choose x) ^ e := by
  obtain ⟨U, hB⟩ := hB
  obtain ⟨p, hB⟩ := hB
  obtain ⟨hpEt, hB⟩ := hB
  obtain ⟨hpSurj, hB⟩ := hB
  obtain ⟨ZU, hB⟩ := hB
  obtain ⟨jU, hB⟩ := hB
  obtain ⟨hcU, hB⟩ := hB
  obtain ⟨eU, hB⟩ := hB
  obtain ⟨hcompU, hB⟩ := hB
  obtain ⟨zU, hB⟩ := hB
  obtain ⟨hgenU, hB⟩ := hB
  obtain ⟨V, hB⟩ := hB
  obtain ⟨q, hB⟩ := hB
  obtain ⟨hqEt, hB⟩ := hB
  obtain ⟨hqSurj, hB⟩ := hB
  obtain ⟨ZV, hB⟩ := hB
  obtain ⟨jV, hB⟩ := hB
  obtain ⟨hcV, hB⟩ := hB
  obtain ⟨eV, hB⟩ := hB
  obtain ⟨hcompV, hB⟩ := hB
  obtain ⟨zV, hB⟩ := hB
  obtain ⟨hgenV, hB⟩ := hB
  obtain ⟨hDomU, hB⟩ := hB
  obtain ⟨hDVRU, hB⟩ := hB
  obtain ⟨hNoethU, hB⟩ := hB
  obtain ⟨hDimU, hB⟩ := hB
  obtain ⟨hDomV, hB⟩ := hB
  obtain ⟨hDVRV, hB⟩ := hB
  obtain ⟨hNoethV, hB⟩ := hB
  obtain ⟨hDimV, hB⟩ := hB
  obtain ⟨φst, hB⟩ := hB
  obtain ⟨hφloc, hB⟩ := hB
  obtain ⟨ϖ, hϖirr, hφϖ, hcompat⟩ := hB

  letI : IsDomain (U.presheaf.stalk (jU zU)) := hDomU
  letI : IsDiscreteValuationRing (U.presheaf.stalk (jU zU)) := hDVRU
  letI : IsNoetherianRing (U.presheaf.stalk (jU zU)) := hNoethU
  letI : Ring.KrullDimLE 1 (U.presheaf.stalk (jU zU)) := hDimU
  letI : IsDomain (V.presheaf.stalk (jV zV)) := hDomV
  letI : IsDiscreteValuationRing (V.presheaf.stalk (jV zV)) := hDVRV
  letI : IsNoetherianRing (V.presheaf.stalk (jV zV)) := hNoethV
  letI : Ring.KrullDimLE 1 (V.presheaf.stalk (jV zV)) := hDimV
  letI : IsLocalHom φst := hφloc
  obtain ⟨F, e, he, hFext, hFscale⟩ := dvrOrdFrac_scaling_of_localHom φst hϖirr hφϖ
  refine ⟨e, he, fun x => ?_⟩
  have hEform := (intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose_spec.1
    U p hpEt hpSurj ZU jU hcU eU hcompU zU hgenU
  have hDform := (intrinsicValuation_existsUnique K Y W k hW ν D hD).choose_spec.1
    V q hqEt hqSurj ZV jV hcV eV hcompV zV hgenV
  set φtot : substackFunctionField Y W →+* substackFunctionField X Z :=
    ((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom) with hφtot
  have hfield : N.fieldIso.toRingHom (φtot x) = ψ (ν.fieldIso x) := by
    simp [hφtot]
  rw [hEform]
  simp only [MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom]
  show Ring.ordFrac (U.presheaf.stalk (jU zU))
      (chartRationalPullback X Z N U p hpEt hpSurj (jU zU)
        (N.fieldIso.toRingHom (φtot x))) = _
  rw [hfield, ← hcompat F hFext (ν.fieldIso x), hFscale, hDform]
  simp only [MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom]
  congr 1

/-- Additive form of a valuation power identity on units: if a valuation pulled back
along a field homomorphism is the `e`-th power of another valuation, then the
corresponding additive orders on units scale by `e`. -/
theorem toAdd_unitsMap_pow {F G : Type u} [Field F] [Field G]
    (vG : G →*₀ WithZero (Multiplicative ℤ)) (vF : F →*₀ WithZero (Multiplicative ℤ))
    (φ : F →+* G) {e : ℕ} (u : Fˣ)
    (hkey : vG (φ (u : F)) = (vF (u : F)) ^ e) :
    (WithZero.unitsWithZeroEquiv
      (Units.map vG.toMonoidHom (Units.map φ.toMonoidHom u))).toAdd =
      (e : ℤ) * (WithZero.unitsWithZeroEquiv (Units.map vF.toMonoidHom u)).toAdd := by
  have hunits : Units.map vG.toMonoidHom (Units.map φ.toMonoidHom u) =
      (Units.map vF.toMonoidHom u) ^ e := by
    apply Units.ext
    simp only [Units.coe_map, Units.val_pow_eq_pow_val]
    exact hkey
  rw [hunits]
  simp [map_pow]

/-- Additive divisorial-order identity from a valuation power identity: reading the
intrinsic valuations through `divisorialOrder`, the order of a pullback along the
composite ring homomorphism is `e` times the order along the target divisor. -/
theorem divisorialOrder_eq_of_valuation_pow (K : Type u) [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))} {k : ℤ} {n : ℕ} {e : ℕ}
    (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) (Z : IntegralClosedSubstack X)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (N : normalizationDatum X Z)
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hkey : ∀ x : substackFunctionField Y W,
      (intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose
          (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom) x) =
        ((intrinsicValuation_existsUnique K Y W k hW ν D hD).choose x) ^ e)
    (u : (substackFunctionField Y W)ˣ) :
    divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
        (Additive.ofMul (Units.map
          (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) =
      (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u) := by
  show (WithZero.unitsWithZeroEquiv (Units.map
        ((intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose.toMonoidHom)
        (Units.map (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom)
          u))).toAdd =
      (e : ℤ) * (WithZero.unitsWithZeroEquiv (Units.map
        ((intrinsicValuation_existsUnique K Y W k hW ν D hD).choose.toMonoidHom) u)).toAdd
  have hunits : Units.map
        ((intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose.toMonoidHom)
        (Units.map (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u) =
      (Units.map ((intrinsicValuation_existsUnique K Y W k hW ν D hD).choose.toMonoidHom) u) ^ e := by
    apply Units.ext
    simp only [Units.coe_map, Units.val_pow_eq_pow_val]
    exact hkey (u : _)
  rw [hunits, map_pow, toAdd_pow, nsmul_eq_mul]

/-- Vertical case for one divisor on the normalization of a reduced inverse-image
component: if the divisor lies in the inverse image under the lift `g` of a divisor `D`
of the target normalization source and of no smaller closed substack, then there is a
nonzero natural number `e` scaling every pulled-back divisorial order to the order
along `D`. -/
@[blueprint "flat_pullback_normalized_divisor_component_vertical"]
theorem flat_pullback_normalized_divisor_component_vertical
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole g ψ)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X)) :
    ∃ (e : ℕ), e ≠ 0 ∧
      ∀ (u : (substackFunctionField Y W)ˣ),
        divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
          (Additive.ofMul (Units.map
            (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) =
          (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u) := by
  have hB := flat_pullback_normalized_divisor_component_vertical_chart K hX hY f hf n hn k hk
    W hW ν Z hZ N hd g hg ψ hψ E hE D hD hcont hmin
  obtain ⟨e, he, hkey⟩ :=
    flat_pullback_normalized_divisor_component_vertical_valuation_pow K hX hY f hf n hn k hk
      W hW ν Z hZ N hd g hg ψ hψ E hE D hD hcont hmin hB
  refine ⟨e, he, fun u => ?_⟩
  exact divisorialOrder_eq_of_valuation_pow K W hW ν Z hd N ψ E hE D hD hkey u

end HodgeAtoms.Stack
