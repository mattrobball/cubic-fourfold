module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.CurveDeltaDimension
import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductAssociativity
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.FlatPullbackClass
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

variable {K : Type} [Field K]

local notation "S₀" => Spec (CommRingCat.of K)
local notation "C₀" => Stacks.Chow.fieldChowSituation K
local notation "ψ(" Z ", " n ")" => AddMonoidHom.comp
  (AddEquiv.toAddMonoidHom (tauCeti_chowEquiv (X := Comma.left Z) (Comma.hom Z) n))
  (chowGroupSchemeStackHom K (Comma.left Z) n)

/-- A morphism of schemes over a field as a morphism of their stacks over the field. -/
theorem trrScheme_map {X Z : Over S₀} (f : X ⟶ Z) :
    ∃ q : StackOver.Hom (schemeOverStack X) (schemeOverStack Z), q.left = schemeStackMap f.left := by
  refine ⟨Over.homMk (schemeStackMap f.left) ?_, rfl⟩
  exact (schemeStackMap_comp_eq f.left Z.hom).symm.trans (congrArg schemeStackMap (Over.w f))

/-- The product formula when the first factor is the class of an integral closed subscheme. -/
theorem trrProduct_generator (L R : Over S₀)
    [IsLocallyNoetherian L.left] [IsLocallyNoetherian R.left]
    [LocallyOfFiniteType L.hom] [LocallyOfFiniteType (L.left ↘ S₀)]
    [LocallyOfFiniteType R.hom] [LocallyOfFiniteType (R.left ↘ S₀)]
    [IsSeparated L.hom] [QuasiCompact L.hom] [IsSeparated R.hom] [QuasiCompact R.hom]
    [IsLocallyNoetherian (Over.mk (pullback.fst L.hom R.hom ≫ L.hom)).left]
    [LocallyOfFiniteType (Over.mk (pullback.fst L.hom R.hom ≫ L.hom)).hom]
    [LocallyOfFiniteType ((Over.mk (pullback.fst L.hom R.hom ≫ L.hom)).left ↘ S₀)]
    (hL : IsSeparatedDMFiniteType (schemeOverStack L))
    (hR : IsSeparatedDMFiniteType (schemeOverStack R))
    (hP : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (pullback.fst L.hom R.hom ≫ L.hom))))
    (x : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst L.hom R.hom ≫ L.hom)))
      (schemeOverStack L)) (hx : x.left = schemeStackMap (pullback.fst L.hom R.hom))
    (y : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst L.hom R.hom ≫ L.hom)))
      (schemeOverStack R)) (hy : y.left = schemeStackMap (pullback.snd L.hom R.hom))
    (prod : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase)
    {V : Scheme.{0}} (i : V ⟶ L.left) [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsIntegral V]
    (d : ℕ) (hV : topologicalKrullDim V = d) (b : ℤ)
    (u : rationalChowGroup (schemeOverStack L).X d)
    (hu : ψ(L, (d : ℤ)).toIntLinearMap.baseChange ℚ u = (1 : ℚ) ⊗ₜ[ℤ]
      Stacks.Chow.properChowPushforward C₀ (i ≫ L.hom) L.hom i rfl d
        (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)
        (Stacks.Chow.fundamentalChowClass C₀ (i ≫ L.hom) d))
    (v : Stack.ChowGroup (schemeStack R.left) b) :
    ψ(Over.mk (pullback.fst L.hom R.hom ≫ L.hom), (d : ℤ) + b).toIntLinearMap.baseChange ℚ
      ((bigJFixed_chow_product hL hR hP x y prod d b).exists.choose u ((1 : ℚ) ⊗ₜ[ℤ] v)) =
    (1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.chowExteriorProduct C₀
      (Stacks.Chow.fieldChowSituation_dimensionFunction_of_isClosed K) L.hom R.hom d b
      (Stacks.Chow.properChowPushforward C₀ (i ≫ L.hom) L.hom i rfl d
        (Stacks.Chow.properPushforwardDescends _ _ _ _ _ _)
        (Stacks.Chow.fundamentalChowClass C₀ (i ≫ L.hom) d) ⊗ₜ[ℤ] ψ(R, b) v) := by
  let P : Over S₀ := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
  let V' : Over S₀ := Over.mk (i ≫ L.hom)
  let W : Over S₀ := Over.mk (pullback.fst (i ≫ L.hom) R.hom ≫ i ≫ L.hom)
  let r₀ := Stacks.Chow.exteriorProductFstMap L.hom R.hom (i ≫ L.hom) i rfl
  let iV : V' ⟶ L := Over.homMk i rfl
  let rW : W ⟶ P := Over.homMk r₀
    (Stacks.Chow.exteriorProductFstMap_comp_structureMorphism L.hom R.hom (i ≫ L.hom) i rfl)
  let mW : W ⟶ V' := Over.homMk (pullback.fst (i ≫ L.hom) R.hom) rfl
  let sW : W ⟶ R := Over.homMk (pullback.snd (i ≫ L.hom) R.hom) pullback.condition.symm
  have cart : IsPullback r₀ (pullback.fst (i ≫ L.hom) R.hom) (pullback.fst L.hom R.hom) i :=
    Stacks.Chow.isPullback_exteriorProductFstMap L.hom R.hom (i ≫ L.hom) i rfl
  have hr₀ : AlgebraicGeometry.IsClosedImmersion r₀ :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion) cart.flip inferInstance
  have : IsProper iV.left := inferInstanceAs (IsProper i)
  have : IsProper rW.left := inferInstanceAs (IsProper r₀)
  have : LocallyOfFiniteType (V'.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType (i ≫ L.hom))
  have : LocallyOfFiniteType (W.left ↘ S₀) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst (i ≫ L.hom) R.hom ≫ i ≫ L.hom))
  have : IsLocallyNoetherian V'.left := LocallyOfFiniteType.isLocallyNoetherian (i ≫ L.hom)
  have : IsLocallyNoetherian W.left :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (i ≫ L.hom) R.hom ≫ i ≫ L.hom)
  have : AlgebraicGeometry.IsIntegral V'.left := ‹AlgebraicGeometry.IsIntegral V›
  have pureV : PureRelativeDimension d (i ≫ L.hom) := by
    refine (pureRelativeDimension_iff_of_field _).2
      ⟨(relativeDimensionLE_iff_of_field _).2 hV.le, TauCeti.isPureDimensional_iff.2 ?_⟩
    intro Z hZ
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ
    subst hZ
    exact (Homeomorph.Set.univ V).isHomeomorph.topologicalKrullDim_eq.trans hV
  have : PureRelativeDimension d sW.left :=
    inferInstanceAs (PureRelativeDimension d (pullback.snd (i ≫ L.hom) R.hom))
  have : Flat sW.left := inferInstanceAs (Flat (pullback.snd (i ≫ L.hom) R.hom))
  have : LocallyOfFiniteType sW.left :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd (i ≫ L.hom) R.hom))
  have gen : Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation K).dimensionFunction (i ≫ L.hom) (genericPoint V) = d :=
    Stacks.Chow.relativeDimension_fieldChowSituation_genericPoint (i ≫ L.hom) hV
  have hrel : Stacks.AlgebraicGeometry.RelativeDimension (pullback.snd (i ≫ L.hom) R.hom) d := by
    have h := Stacks.Chow.relativeDimension_of_isIntegral_over_field K (i ≫ L.hom)
    rw [gen, Int.toNat_natCast] at h
    exact Stacks.Chow.relativeDimension_pullbackSnd (i ≫ L.hom) h R.hom
  have : IsSeparated V'.hom := inferInstanceAs (IsSeparated (i ≫ L.hom))
  have : QuasiCompact V'.hom := inferInstanceAs (QuasiCompact (i ≫ L.hom))
  have : LocallyOfFiniteType V'.hom := inferInstanceAs (LocallyOfFiniteType (i ≫ L.hom))
  have : IsSeparated W.hom :=
    inferInstanceAs (IsSeparated (pullback.fst (i ≫ L.hom) R.hom ≫ i ≫ L.hom))
  have : QuasiCompact W.hom :=
    inferInstanceAs (QuasiCompact (pullback.fst (i ≫ L.hom) R.hom ≫ i ≫ L.hom))
  have : LocallyOfFiniteType W.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst (i ≫ L.hom) R.hom ≫ i ≫ L.hom))
  have hV' : IsSeparatedDMFiniteType (schemeOverStack V') := schemeStackOver_dm_ft V'
  have hW : IsSeparatedDMFiniteType (schemeOverStack W) := schemeStackOver_dm_ft W
  obtain ⟨qi, hqi⟩ := trrScheme_map iV
  obtain ⟨qr, hqr⟩ := trrScheme_map rW
  obtain ⟨qm, hqm⟩ := trrScheme_map mW
  have hi : IsProperMorphismDMStacks hV' hL qi :=
    isProperMorphismDMStacks_of_isClosedImmersion hV' hL qi
      (by rw [hqi]; exact schemeStackMap_isClosedImmersion i)
  have hr : IsProperMorphismDMStacks hW hP qr :=
    isProperMorphismDMStacks_of_isClosedImmersion hW hP qr
      (by rw [hqr]; exact schemeStackMap_isClosedImmersion r₀)
  have sq : IsTwoCartesian qm.left qr.left qi.left x.left := by
    rw [hqm, hqr, hqi, hx]
    exact schemePullbackIsTwoCartesian cart.flip
  let f : StackOver.Hom (schemeOverStack W) (schemeOverStack R) :=
    show (schemeOverStack W).toOver ⟶ (schemeOverStack R).toOver from qr ≫ y
  have hf : f.left = schemeStackMap sW.left := by
    change qr.left.vcomp y.left = _
    rw [hqr, hy]
    exact (schemeStackMap_comp_eq _ _).symm.trans (congrArg schemeStackMap
      (Stacks.Chow.exteriorProductFstMap_snd L.hom R.hom (i ≫ L.hom) i rfl))
  have flat : IsFlatMorphismDMStacks f.left := by
    rw [hf]; exact schemeStackMap_isFlatMorphismDMStacks
  have pure : IsPureRelativeDimensionDMStacks f.left d := by
    rw [hf]; exact schemeStackMap_isPureRelativeDimensionDMStacks
  have image := LinearMap.congr_fun (bigJFixed_product_image hL hR hP x y prod hV' qi hi hW qr hr
    qm sq d b d (add_comm b (d : ℤ)) flat pure) ((1 : ℚ) ⊗ₜ[ℤ] v)
  have hu' : u = chowProperPushforward K d hV' hL qi hi
      (closedSubstackFundamentalChowClass (schemeOverStack V') hV' (ClosedSubstack.top _) d) := by
    apply (trrScheme_equiv L d).2
    refine hu.trans (Eq.symm ?_)
    refine (trrScheme_push V' L iV d hV' hL qi hqi hi _).trans ?_
    exact congrArg _ (trrScheme_top V' d hV hV')
  rw [hu']
  refine (congrArg _ image).trans ?_
  refine (trrScheme_push W P rW (d + b) hW hP qr hqr hr _).trans ?_
  refine (congrArg _ (trrScheme_flat W R sW d hrel b (d + b) (add_comm b (d : ℤ)) hW hR f hf
    flat pure _)).trans ?_
  exact congrArg (fun t => (1 : ℚ) ⊗ₜ[ℤ] t)
    (trrProduct_closed K L.hom R.hom i d gen hrel b (ψ(R, b) v)).symm

/-- The exterior product of scheme stacks over a field is the exterior product of Chow groups
of schemes. -/
@[blueprint "HodgeAtoms.trrProduct_scheme"]
theorem trrProduct_scheme (L R : Over S₀)
    [IsLocallyNoetherian L.left] [IsLocallyNoetherian R.left]
    [LocallyOfFiniteType L.hom] [LocallyOfFiniteType (L.left ↘ S₀)]
    [LocallyOfFiniteType R.hom] [LocallyOfFiniteType (R.left ↘ S₀)]
    [IsSeparated L.hom] [QuasiCompact L.hom] [IsSeparated R.hom] [QuasiCompact R.hom]
    [IsLocallyNoetherian (Over.mk (pullback.fst L.hom R.hom ≫ L.hom)).left]
    [LocallyOfFiniteType (Over.mk (pullback.fst L.hom R.hom ≫ L.hom)).hom]
    [LocallyOfFiniteType ((Over.mk (pullback.fst L.hom R.hom ≫ L.hom)).left ↘ S₀)]
    (hL : IsSeparatedDMFiniteType (schemeOverStack L))
    (hR : IsSeparatedDMFiniteType (schemeOverStack R))
    (hP : IsSeparatedDMFiniteType (schemeOverStack (Over.mk (pullback.fst L.hom R.hom ≫ L.hom))))
    (x : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst L.hom R.hom ≫ L.hom)))
      (schemeOverStack L)) (hx : x.left = schemeStackMap (pullback.fst L.hom R.hom))
    (y : StackOver.Hom (schemeOverStack (Over.mk (pullback.fst L.hom R.hom ≫ L.hom)))
      (schemeOverStack R)) (hy : y.left = schemeStackMap (pullback.snd L.hom R.hom))
    (prod : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase)
    (a b : ℤ) (u : Stack.ChowGroup (schemeStack L.left) a)
    (v : Stack.ChowGroup (schemeStack R.left) b) :
    ψ(Over.mk (pullback.fst L.hom R.hom ≫ L.hom), a + b).toIntLinearMap.baseChange ℚ
      ((bigJFixed_chow_product hL hR hP x y prod a b).exists.choose
        ((1 : ℚ) ⊗ₜ[ℤ] u) ((1 : ℚ) ⊗ₜ[ℤ] v)) =
    (1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.chowExteriorProduct C₀
      (Stacks.Chow.fieldChowSituation_dimensionFunction_of_isClosed K) L.hom R.hom a b
      (ψ(L, a) u ⊗ₜ[ℤ] ψ(R, b) v) := by
  obtain ⟨E, hE⟩ := (trrScheme_equiv L a).1
  let F := (bigJFixed_chow_product hL hR hP x y prod a b).exists.choose
  let G₁ := (ψ(Over.mk (pullback.fst L.hom R.hom ≫ L.hom), a + b).toIntLinearMap.baseChange
    ℚ).toAddMonoidHom.comp ((F.flip ((1 : ℚ) ⊗ₜ[ℤ] v)).toAddMonoidHom.comp
      ((TensorProduct.mk ℤ ℚ (Stack.ChowGroup (schemeStack L.left) a) 1).toAddMonoidHom.comp
        E.symm.toAddMonoidHom))
  let G₂ := (TensorProduct.mk ℤ ℚ (Stacks.Chow.chowGroup C₀ (pullback.fst L.hom R.hom ≫ L.hom)
    (a + b)) 1).toAddMonoidHom.comp ((Stacks.Chow.chowExteriorProduct C₀
    (Stacks.Chow.fieldChowSituation_dimensionFunction_of_isClosed K) L.hom R.hom a b).comp
      ((TensorProduct.mk ℤ (Stacks.Chow.chowGroup C₀ L.hom a) (Stacks.Chow.chowGroup C₀ R.hom b)).flip
        (ψ(R, b) v)).toAddMonoidHom)
  have : CompactSpace L.left :=
    ⟨QuasiCompact.isCompact_preimage (f := L.hom) Set.univ isOpen_univ isCompact_univ⟩
  have key : G₁ = G₂ := by
    apply trrChow_ext K L.hom a
    intro V i _ _ d hd hV
    subst hd
    refine trrProduct_generator L R hL hR hP x hx y hy prod i d hV b _ ?_ v
    refine (LinearMap.baseChange_tmul _ _ _).trans (congrArg (fun t => (1 : ℚ) ⊗ₜ[ℤ] t) ?_)
    exact (hE _).symm.trans (E.apply_symm_apply _)
  have h := DFunLike.congr_fun key (E u)
  have e : E.symm (E u) = u := E.symm_apply_apply u
  have h' : G₁ (E u) = ψ(Over.mk (pullback.fst L.hom R.hom ≫ L.hom), a + b).toIntLinearMap.baseChange
      ℚ (F ((1 : ℚ) ⊗ₜ[ℤ] u) ((1 : ℚ) ⊗ₜ[ℤ] v)) := by
    rw [← e]; exact congrArg G₁ (congrArg E e)
  refine h'.symm.trans (h.trans ?_)
  exact congrArg (fun t => (1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.chowExteriorProduct C₀
    (Stacks.Chow.fieldChowSituation_dimensionFunction_of_isClosed K) L.hom R.hom a b
      (t ⊗ₜ[ℤ] ψ(R, b) v)) (hE u)

end HodgeAtoms
