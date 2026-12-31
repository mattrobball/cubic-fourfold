module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.FiniteType
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.reduced_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.split_torus_irreducible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_geom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace HodgeAtoms.Stack

/-- A finite endomorphism of an affine integral scheme of finite dimension is surjective. -/
theorem surjective_of_isFinite_endomorphism {X : Scheme.{0}} [IsAffine X] [IsIntegral X]
    [FiniteRingKrullDim Γ(X, ⊤)] (f : X ⟶ X) [IsFinite f] : Surjective f := by
  let φ : Γ(X, ⊤) ⟶ Γ(X, ⊤) := f.appTop
  have e : f = X.isoSpec.hom ≫ Spec.map φ ≫ X.isoSpec.inv := by
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hφ : IsFinite (Spec.map φ) := by
    have : Spec.map φ = X.isoSpec.inv ≫ f ≫ X.isoSpec.hom := by
      rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  have hi : φ.hom.IsIntegral := ((IsFinite.SpecMap_iff φ).mp hφ).to_isIntegral
  have hs : Surjective (Spec.map φ) :=
    ⟨hi.comap_surjective (RingHom.injective_of_isIntegral_of_ringKrullDim_le φ.hom hi le_rfl)⟩
  rw [e]
  infer_instance

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The orbit map of a complex point of the total space of a torsor over a separated base is
finite. -/
theorem torsor_orbit_isFinite {G : Over S} [GrpObj G] {U B : Over S} [ModObj G U]
    (π : U ⟶ B) [IsFppfGTorsor (G := G) π] [IsSeparated B.hom] (u : ComplexPoint U) :
    IsFinite (lift (𝟙 G) (toUnit G ≫ u) ≫ γ[G, U]).left := by
  let o : G ⟶ U := lift (𝟙 G) (toUnit G ≫ u) ≫ γ[G, U]
  have ho : o ≫ π = toUnit G ≫ u ≫ π := by
    change (lift (𝟙 G) (toUnit G ≫ u) ≫ γ[G, U]) ≫ π = _
    rw [Category.assoc, IsFppfGTorsor.actOver (G := G) (π := π), ← Category.assoc, lift_snd,
      Category.assoc]
  have hg : ∀ {W : Over S} (m : W ⟶ G), m ≫ o = m • (toUnit W ≫ u) := fun m => by
    change m ≫ lift (𝟙 G) (toUnit G ≫ u) ≫ γ[G, U] = lift m (toUnit _ ≫ u) ≫ γ[G, U]
    rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc]
    congr 3
    exact toUnit_unique _ _
  have key : ∀ s : PullbackCone π (u ≫ π), ∃! m : s.pt ⟶ G, m • (toUnit s.pt ≫ u) = s.fst :=
    fun s => IsFppfGTorsor.existsUnique_smul_eq (G := G) π (toUnit s.pt ≫ u) s.fst (by
      rw [Category.assoc, s.condition]
      congr 1
      exact toUnit_unique _ _)
  have hp : IsPullback o (toUnit G) π (u ≫ π) :=
    ⟨⟨ho⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (key s).choose)
      (fun s => (hg _).trans (key s).choose_spec.1) (fun s => toUnit_unique _ _)
      (fun s m hm _ => (key s).choose_spec.2 m ((hg m).symm.trans hm))⟩⟩
  have hp' : IsPullback o.left (toUnit G).left π.left (u ≫ π).left := hp.map (Over.forget S)
  have hy : IsFinite (u ≫ π).left := by
    have : IsFinite ((u ≫ π).left ≫ B.hom) := by
      rw [Over.w (u ≫ π)]
      change IsFinite (𝟙 S)
      infer_instance
    exact IsFinite.of_comp _ B.hom
  exact MorphismProperty.of_isPullback (P := @IsFinite) hp'.flip hy

variable {r : ℕ}

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Every finite endomorphism of the scheme underlying a split torus is surjective. -/
theorem splitTorus_finite_endomorphism_surjective (θ : (T).X ⟶ (T).X) [IsFinite θ.left] :
    Surjective θ.left := by
  have hsm : Smooth (T).X.hom := splitTorus_smooth r
  have h1 : AlgebraicGeometry.IsReduced (T).X.left := isReduced_of_smooth (T).X.hom
  have h2 : GeometricallyIrreducible (T).X.hom := splitTorus_geometricallyIrreducible (ULift (Fin r))
  have h3 : IrreducibleSpace (T).X.left := GeometricallyIrreducible.irreducibleSpace (T).X.hom (T).X.hom.isOpenMap
  have h4 : IsIntegral (T).X.left := isIntegral_of_irreducibleSpace_of_isReduced _
  have ha : IsAffine (T).X.left := isAffine_of_isAffineHom (T).X.hom
  have h5 : (T).X.hom.appTop.hom.FiniteType := by
    have : LocallyOfFiniteType (T).X.hom := inferInstance
    exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp this
  let c : ℂ →+* Γ((T).X.left, ⊤) :=
    (T).X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  have hc : c.FiniteType := h5.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).2)
  let _ : Algebra ℂ Γ((T).X.left, ⊤) := c.toAlgebra
  have : Algebra.FiniteType ℂ Γ((T).X.left, ⊤) := hc
  have : FiniteRingKrullDim Γ((T).X.left, ⊤) :=
    TauCeti.finiteRingKrullDim_of_finiteType (k := ℂ) _
  exact surjective_of_isFinite_endomorphism θ.left

/-- Let `i : U ⟶ V` be a finite map between the total spaces of two torsors under the same split
torus over the complex numbers, and suppose that it covers a map `g : B ⟶ C` of the bases. Then
the map from `U` to the pullback of `V` along `g` is finite and surjective. (The map `i` need not
respect the actions.) -/
theorem torsorMap_toPullback_finite {U V B C : Over S}
    [ModObj (T).X U] [ModObj (T).X V] (π : U ⟶ B) (ρ : V ⟶ C)
    [IsFppfGTorsor (G := (T).X) π] [IsFppfGTorsor (G := (T).X) ρ]
    [IsSeparated B.hom] [IsSeparated C.hom] [IsSeparated V.hom] [LocallyOfFiniteType B.hom]
    (i : U ⟶ V) (g : B ⟶ C) [IsFinite i.left] (hg : i ≫ ρ = π ≫ g) :
    ∃ f : U.left ⟶ pullback g.left ρ.left,
      f ≫ pullback.fst g.left ρ.left = π.left ∧ f ≫ pullback.snd g.left ρ.left = i.left ∧
      IsFinite f ∧ Surjective f := by
  have hg' : π.left ≫ g.left = i.left ≫ ρ.left := (congrArg CommaMorphism.left hg).symm
  let f : U.left ⟶ pullback g.left ρ.left := pullback.lift π.left i.left hg'
  have h1 : f ≫ pullback.fst g.left ρ.left = π.left := pullback.lift_fst _ _ _
  have h2 : f ≫ pullback.snd g.left ρ.left = i.left := pullback.lift_snd _ _ _
  have hsg : IsSeparated g.left := by
    have : IsSeparated (g.left ≫ C.hom) := by rw [Over.w g]; infer_instance
    exact IsSeparated.of_comp g.left C.hom
  have hf : IsFinite f := by
    have : IsFinite (f ≫ pullback.snd g.left ρ.left) := by rw [h2]; infer_instance
    exact IsFinite.of_comp f (pullback.snd g.left ρ.left)
  refine ⟨f, h1, h2, hf, ?_⟩
  let P : Over S := Over.mk (pullback.fst g.left ρ.left ≫ B.hom)
  let R : U ⟶ P := Over.homMk f (by
    change f ≫ pullback.fst g.left ρ.left ≫ B.hom = U.hom
    rw [← Category.assoc, h1, Over.w])
  let p₁ : P ⟶ B := Over.homMk (pullback.fst g.left ρ.left) rfl
  let p₂ : P ⟶ V := Over.homMk (pullback.snd g.left ρ.left) (by
    change pullback.snd g.left ρ.left ≫ V.hom = pullback.fst g.left ρ.left ≫ B.hom
    rw [← Over.w ρ, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w])
  have hR1 : R ≫ p₁ = π := Over.OverMorphism.ext h1
  have hR2 : R ≫ p₂ = i := Over.OverMorphism.ext h2
  have hp : p₁ ≫ g = p₂ ≫ ρ := Over.OverMorphism.ext pullback.condition
  have hρ : Flat ρ.left := IsFppfGTorsor.isFlat (G := (T).X)
  have hρ' : LocallyOfFinitePresentation ρ.left :=
    IsFppfGTorsor.locallyOfFinitePresentation (G := (T).X)
  have hloc : LocallyOfFiniteType P.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst g.left ρ.left ≫ B.hom))
  have hπ : Surjective π.left := IsFppfGTorsor.isSurjective (G := (T).X)
  have hπ' : LocallyOfFinitePresentation π.left :=
    IsFppfGTorsor.locallyOfFinitePresentation (G := (T).X)
  have hR : IsProper R.left := inferInstanceAs (IsProper f)
  refine seidelComplexPointSurjective R fun y => ?_
  obtain ⟨u, hu⟩ := exists_complexPoint_lift_of_surjective π (y ≫ p₁ : ComplexPoint B)
  have hu' : u ≫ π = y ≫ p₁ := hu
  let o : (T).X ⟶ U := lift (𝟙 _) (toUnit _ ≫ u) ≫ γ[(T).X, U]
  let v : ComplexPoint V := y ≫ p₂
  let o' : (T).X ⟶ V := lift (𝟙 _) (toUnit _ ≫ v) ≫ γ[(T).X, V]
  have ho : o ≫ π = toUnit _ ≫ y ≫ p₁ := by
    change (lift (𝟙 _) (toUnit _ ≫ u) ≫ γ[(T).X, U]) ≫ π = _
    rw [Category.assoc, IsFppfGTorsor.actOver (G := (T).X) (π := π), ← Category.assoc, lift_snd,
      Category.assoc, hu']
  obtain ⟨θ, hθ, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := (T).X) ρ (toUnit _ ≫ v) (o ≫ i) (by
    rw [Category.assoc o, hg, ← Category.assoc o, ho]
    change (toUnit _ ≫ y ≫ p₂) ≫ ρ = (toUnit _ ≫ y ≫ p₁) ≫ g
    simp only [Category.assoc]
    rw [hp])
  have hθ' : θ ≫ o' = o ≫ i := by
    refine Eq.trans ?_ hθ
    change θ ≫ lift (𝟙 _) (toUnit _ ≫ v) ≫ γ[(T).X, V] = lift θ (toUnit _ ≫ v) ≫ γ[(T).X, V]
    rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc]
    congr 3
    exact toUnit_unique _ _
  have hof : IsFinite o.left := torsor_orbit_isFinite π u
  have hof' : IsFinite o'.left := torsor_orbit_isFinite ρ v
  have hθf : IsFinite θ.left := by
    have : IsFinite (θ.left ≫ o'.left) := by
      rw [← Over.comp_left, hθ', Over.comp_left]
      infer_instance
    exact IsFinite.of_comp θ.left o'.left
  have hθs : Surjective θ.left := splitTorus_finite_endomorphism_surjective θ
  have hunit : (1 : 𝟙_ (Over S) ⟶ (T).X) ≫ o' = v := by
    change 1 ≫ lift (𝟙 _) (toUnit _ ≫ v) ≫ γ[(T).X, V] = v
    rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc,
      toUnit_unique (1 ≫ toUnit _) (𝟙 _)]
    exact (congrArg (fun z : 𝟙_ (Over S) ⟶ V => lift 1 z ≫ γ[(T).X, V])
      (Category.id_comp (X := 𝟙_ (Over S)) v)).trans (@one_smul (𝟙_ (Over S) ⟶ (T).X) (𝟙_ (Over S) ⟶ V) _ _ v)
  have hGlft : LocallyOfFiniteType θ.left := inferInstance
  obtain ⟨m, hm⟩ := exists_complexPoint_lift_of_surjective θ
    ((1 : 𝟙_ (Over S) ⟶ (T).X) : ComplexPoint (T).X)
  have hm' : m ≫ θ = (1 : 𝟙_ (Over S) ⟶ (T).X) := hm
  let w : ComplexPoint U := m ≫ o
  have hw1 : w ≫ π = y ≫ p₁ := by
    change (m ≫ o) ≫ π = _
    rw [Category.assoc, ho, ← Category.assoc, toUnit_unique (m ≫ toUnit _) (𝟙 _)]
    exact Category.id_comp _
  have hw2 : w ≫ i = y ≫ p₂ := by
    change (m ≫ o) ≫ i = _
    rw [Category.assoc, ← hθ', ← Category.assoc, hm']
    exact hunit
  refine ⟨w, ?_⟩
  change w ≫ R = y
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (congrArg CommaMorphism.left
      (show (w ≫ R) ≫ p₁ = y ≫ p₁ by rw [Category.assoc, hR1, hw1]))
  · exact (congrArg CommaMorphism.left
      (show (w ≫ R) ≫ p₂ = y ≫ p₂ by rw [Category.assoc, hR2, hw2]))

/-- In the situation of `torsorMap_toPullback_finite` with a proper base `B`, the map of the
bases is finite, and it is surjective when `i` is. -/
theorem torsorMap_base_finite {U V B C : Over S}
    [ModObj (T).X U] [ModObj (T).X V] (π : U ⟶ B) (ρ : V ⟶ C)
    [IsFppfGTorsor (G := (T).X) π] [IsFppfGTorsor (G := (T).X) ρ]
    [IsProper B.hom] [IsSeparated C.hom] [IsSeparated V.hom]
    (i : U ⟶ V) (g : B ⟶ C) [IsFinite i.left] [Surjective i.left] (hg : i ≫ ρ = π ≫ g) :
    IsFinite g.left ∧ Surjective g.left := by
  obtain ⟨f, h1, h2, _, hs⟩ := torsorMap_toPullback_finite (r := r) π ρ i g hg
  have hg' : i.left ≫ ρ.left = π.left ≫ g.left := congrArg CommaMorphism.left hg
  have hρ : Surjective ρ.left := IsFppfGTorsor.isSurjective (G := (T).X)
  have hpr : IsProper g.left := by
    have : IsProper (g.left ≫ C.hom) := by rw [Over.w g]; infer_instance
    exact IsProper.of_comp g.left C.hom
  constructor
  · apply isFinite_of_isProper_of_finite_fibres
    intro y
    obtain ⟨v, rfl⟩ := ρ.left.surjective y
    have hv : (i.left ⁻¹' {v}).Finite := i.left.finite_preimage_singleton v
    refine (hv.image π.left).subset fun x hx => ?_
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x v hx
    obtain ⟨u, rfl⟩ := f.surjective z
    refine ⟨u, ?_, ?_⟩
    · change i.left u = v
      rw [← h2, Scheme.Hom.comp_apply, hz2]
    · rw [← h1, Scheme.Hom.comp_apply, hz1]
  · have : Surjective (π.left ≫ g.left) := by rw [← hg']; infer_instance
    exact Surjective.of_comp π.left g.left

end HodgeAtoms.Stack
