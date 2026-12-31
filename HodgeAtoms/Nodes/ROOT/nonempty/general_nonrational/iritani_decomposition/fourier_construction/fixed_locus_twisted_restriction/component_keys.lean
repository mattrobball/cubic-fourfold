module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_constant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.key_multiplicity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_shapes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.connected_shapes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_constant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.germ_iso
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_mark
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Classical
open Opposite AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
open Finset
/-- A selected key determines the full orbit and its multiplicities on the component. -/
theorem bigJFixed_component_keys :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
      ∀ (m₀ : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)),
      let n := m₀ + 1
    let hT : IsSplitTorusOver T' := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (c : ConnectedComponents (StackPoints R.stackOver.X))
      (I : FixedComponentLocalizationInclusion X R.toOriginalOver c),
    let F := trivialEquivariantDMStack I.stack I.isDM 1
    ∀ (x : LocalizedEquivariantChow F), x ≠ 0 →
    ∀ (L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X),
      IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') (Fin.last m₀) L →
      IsNilpotent (localizedEquivariantChernCap F
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' F.stack X.stack
          F.action X.action I.equivariant).left L) 1) →
        let pt := Over.mk (𝟙 S)
        let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
        let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
          (show MarkedMapObject Y.over.hom (𝟙 S) n from
            ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
        let Key := Σ k : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin k) ×
          (Fin k → effectiveNumericalCurveClasses Y.over.hom)
        ∀ (K : Finset Key), (∀ g, g ∈ K ↔ ∃ a, IsBigJFixedShape Y F₀ i₀ (fam a) g) →
        ∀ {s : ℕ} (e : effectiveNumericalCurveClasses F₀.over.hom) (σ : Fin m₀ → Fin s)
          (d : Fin s → effectiveNumericalCurveClasses Y.over.hom),
        (⟨s,e,σ,d⟩ : Key) ∈ K →
        let key := fun π : Equiv.Perm (Fin s) => (⟨s,e,π ∘ σ,d ∘ π.symm⟩ : Key)
        (∀ a g, g ∈ K ↔ IsBigJFixedShape Y F₀ i₀ (fam a) g) ∧
        K = univ.image key ∧
        ∀ g ∈ K, K.card * #{π | key π = g} = s.factorial := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix m₀ β n hT b
  have const := bigJFixed_shape_constant Y F₀ i₀ hfix m₀ β b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro X
  let := (torusReparametrizations_isFiltered hT).1
  intro R c I F x hx L hL hnil pt q fam Key K hK s e σ d hg key
  have allKeys (a : I.stack.val.obj ⟨op pt⟩) (g : Key) :
      g ∈ K ↔ IsBigJFixedShape Y F₀ i₀ (fam a) g := by
    rw [hK]
    exact ⟨fun ⟨u,h⟩ => const R c I x hx L hL hnil g u a h, fun h => ⟨a,h⟩⟩
  obtain ⟨u,h⟩ := (hK _).mp hg
  have orbit : K = univ.image key := by
    apply Finset.ext
    intro g
    rw [allKeys u g,bigJFixed_shape_orbit Y F₀ i₀ (fam u) e σ d h g]
    constructor
    · rintro ⟨π,hπ⟩
      exact mem_image.mpr ⟨π,mem_univ _,hπ.symm⟩
    · intro hg'
      obtain ⟨π,_,hp⟩ := mem_image.mp hg'
      exact ⟨π,hp.symm⟩
  refine ⟨allKeys,orbit,?_⟩
  intro g hg'
  have count {C Γ : Type} (e₀ : C) (d₀ : Fin s → Γ)
      (K₀ : Finset (Σ t : ℕ, C × (Fin m₀ → Fin t) × (Fin t → Γ)))
      (g₀) (hg₀ : g₀ ∈ K₀) :
      let k := fun π : Equiv.Perm (Fin s) =>
        (⟨s,e₀,π ∘ σ,d₀ ∘ π.symm⟩ : Σ t : ℕ, C × (Fin m₀ → Fin t) × (Fin t → Γ))
      (∀ z, z ∈ K₀ ↔ ∃ π, z = k π) →
      K₀.card * (univ.filter fun π => k π = g₀).card = s.factorial := by
    intro k hk
    have eq : K₀ = univ.image k := by
      ext z
      rw [hk, mem_image]
      exact ⟨fun ⟨π,hπ⟩ => ⟨π,mem_univ _,hπ.symm⟩,fun ⟨π,_,hπ⟩ => ⟨π,hπ.symm⟩⟩
    subst K₀
    exact (bigJFixed_key_multiplicity e₀ σ d₀ g₀ hg₀).1
  have t := count e d K g hg' fun z => (allKeys u z).trans
    (bigJFixed_shape_orbit Y F₀ i₀ (fam u) e σ d h z)
  refine Eq.trans (congrArg (K.card * ·) (congrArg Finset.card ?_)) t
  exact congrArg (fun dec => @Finset.filter _ (fun π => key π = g) dec univ) (Subsingleton.elim _ _)
end HodgeAtoms
