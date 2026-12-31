module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
public import HodgeAtoms.Nodes.«def».scheme_grr.operations
import HodgeAtoms.Nodes.«def».scheme_grr.operations.map.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

/-! # Rational Chow groups of scheme stacks and of schemes, in all degrees at once -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

open Stack

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
set_option quotPrecheck false in
local notation "CS[" s "]" => DirectSum ℤ (fun j : ℤ => ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ s j)
local notation "φ(" Z ", " n ")" => LinearMap.baseChange ℚ (AddMonoidHom.toIntLinearMap
  (AddMonoidHom.comp (AddEquiv.toAddMonoidHom (tauCeti_chowEquiv (X := Comma.left Z) (Comma.hom Z) n))
    (chowGroupSchemeStackHom ℂ (Comma.left Z) n)))

/-- The comparison of the rational Chow groups of the stack of a scheme `Z` with those of `Z`, in all
degrees. The structure map of `Z` may be written in another equal form `s`. -/
def qrrFlowGRRScheme (Z : Over B₀) [IsLocallyNoetherian Z.left] (s : Z.left ⟶ B₀)
    [LocallyOfFiniteType s] (h : Z.hom = s) : CH[schemeOverStack Z] →ₗ[ℚ] CS[s] :=
  have : LocallyOfFiniteType (Z.left ↘ B₀) := by subst h; exact ‹LocallyOfFiniteType Z.hom›
  DirectSum.lmap fun n => LinearMap.baseChange ℚ (AddMonoidHom.toIntLinearMap (AddMonoidHom.comp
    (AddEquiv.toAddMonoidHom (tauCeti_chowEquiv (X := Z.left) s n))
      (chowGroupSchemeStackHom ℂ Z.left n)))

/-- The comparison of rational Chow groups in one degree. -/
theorem qrrFlowGRRScheme_lof (Z : Over B₀) [IsLocallyNoetherian Z.left]
    [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType (Z.left ↘ B₀)] (n : ℤ)
    (z : rationalChowGroup (schemeOverStack Z).X n) :
    qrrFlowGRRScheme Z Z.hom rfl (DirectSum.lof ℚ ℤ _ n z) = DirectSum.lof ℚ ℤ _ n (φ(Z, n) z) :=
  DirectSum.lmap_lof ..

/-- The comparison of rational Chow groups is injective. -/
theorem qrrFlowGRRScheme_injective (Z : Over B₀) [IsLocallyNoetherian Z.left] (s : Z.left ⟶ B₀)
    [LocallyOfFiniteType s] (h : Z.hom = s) : Function.Injective (qrrFlowGRRScheme Z s h) := by
  subst h
  have : LocallyOfFiniteType (Z.left ↘ B₀) := ‹LocallyOfFiniteType Z.hom›
  exact (DirectSum.lmap_injective _).mpr fun n => (trrScheme_equiv Z n).2

/-- The comparison of rational Chow groups commutes with proper pushforward. -/
theorem qrrFlowGRRScheme_push {X Z : Over B₀} [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Z.left] (sX : X.left ⟶ B₀) [LocallyOfFiniteType sX] (eX : X.hom = sX)
    (sZ : Z.left ⟶ B₀) [LocallyOfFiniteType sZ] (eZ : Z.hom = sZ) (f : X.left ⟶ Z.left)
    [IsProper f] (hf : f ≫ sZ = sX) (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (q : StackOver.Hom (schemeOverStack X) (schemeOverStack Z)) (hq : q.left = schemeStackMap f)
    (hp : IsProperMorphismDMStacks hX hZ q) (z : CH[schemeOverStack X]) :
    qrrFlowGRRScheme Z sZ eZ (qrrFlowGRRPush hX hZ q hp z) =
      Stacks.Chow.rationalProperChowPushforward C₀ sX sZ (f := f) hf
        (qrrFlowGRRScheme X sX eX z) := by
  subst eX eZ
  have : LocallyOfFiniteType (Z.left ↘ B₀) := ‹LocallyOfFiniteType Z.hom›
  have : LocallyOfFiniteType (X.left ↘ B₀) := ‹LocallyOfFiniteType X.hom›
  let f' : X ⟶ Z := Over.homMk f hf
  have : IsProper f'.left := ‹IsProper f›
  suffices h : (qrrFlowGRRScheme Z Z.hom rfl) ∘ₗ (qrrFlowGRRPush hX hZ q hp) =
      (Stacks.Chow.rationalProperChowPushforward C₀ X.hom Z.hom (f := f) hf) ∘ₗ
        (qrrFlowGRRScheme X X.hom rfl) from LinearMap.congr_fun h z
  refine DirectSum.linearMap_ext ℚ fun n => LinearMap.ext fun z => ?_
  refine (congrArg (⇑(qrrFlowGRRScheme Z Z.hom rfl)) (qrrFlowGRRPush_lof hX hZ q hp n z)).trans ?_
  refine (qrrFlowGRRScheme_lof Z n _).trans ?_
  refine Eq.trans ?_ (congrArg (⇑(Stacks.Chow.rationalProperChowPushforward C₀ X.hom Z.hom (f := f) hf))
    (qrrFlowGRRScheme_lof X n z)).symm
  refine Eq.trans ?_ (Stacks.Chow.rationalChowMap_lof _ _ _ _ _ _ _).symm
  exact congrArg _ (trrScheme_push X Z f' n hX hZ q hq hp z)

private theorem pull_degree (Z X : Over B₀) [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Z.left] [LocallyOfFiniteType X.hom] [LocallyOfFiniteType (X.left ↘ B₀)]
    [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType (Z.left ↘ B₀)] (f : X ⟶ Z) [Flat f.left]
    [LocallyOfFiniteType f.left] (d : ℕ) [PureRelativeDimension d f.left]
    (hd : Stacks.AlgebraicGeometry.RelativeDimension f.left d) (n : ℤ)
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (q : StackOver.Hom (schemeOverStack X) (schemeOverStack Z)) (hq : q.left = schemeStackMap f.left)
    (hf : IsFlatMorphismDMStacks q.left) (hp : IsPureRelativeDimensionDMStacks q.left d)
    (z : rationalChowGroup (schemeOverStack Z).X n) :
    φ(X, n + d) (rationalChowFlatPullback hX hZ q hf d hp n z) =
      (Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ X.hom Z.hom f.left (Over.w f) d hd
        n).toIntLinearMap.baseChange ℚ (φ(Z, n) z) := by
  have h := (congrArg (⇑φ(X, n + d)) (rationalChowReindex_rfl _)).symm.trans
    (trrScheme_flat X Z f d hd n (n + d) rfl hX hZ q hq hf hp z)
  have e : (Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom (k := n + d) rfl).toAddMonoidHom.comp
      (Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ X.hom Z.hom f.left (Over.w f) d hd n) =
      Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ X.hom Z.hom f.left (Over.w f) d hd n :=
    AddMonoidHom.ext fun a => Stacks.Chow.chowGroupDegreeEquiv_self C₀ X.hom (k := n + d) rfl
      (Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ X.hom Z.hom f.left (Over.w f) d hd n a)
  rwa [e] at h

private theorem pull_total {X Z : Over B₀} [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Z.left] (sZ : Z.left ⟶ B₀) [LocallyOfFiniteType sZ] (eZ : Z.hom = sZ)
    (f : X.left ⟶ Z.left) [Flat f] [LocallyOfFiniteType f] (d : ℕ)
    [PureRelativeDimension d f] (hd : Stacks.AlgebraicGeometry.RelativeDimension f d)
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (q : StackOver.Hom (schemeOverStack X) (schemeOverStack Z)) (hq : q.left = schemeStackMap f)
    (hf : IsFlatMorphismDMStacks q.left) (hp : IsPureRelativeDimensionDMStacks q.left d)
    (z : CH[schemeOverStack Z]) (sX : X.left ⟶ B₀) [LocallyOfFiniteType sX] (e : X.hom = sX)
    (w : f ≫ sZ = sX) :
    qrrFlowGRRScheme X sX e (qrrFlowGRRPull hX hZ q hf d hp z) =
      Stacks.Chow.rationalChowMap C₀ sX sZ (fun n => n + (d : ℤ)) (fun n =>
        Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ sX sZ f w d hd n)
          (qrrFlowGRRScheme Z sZ eZ z) := by
  subst e eZ
  have : LocallyOfFiniteType (Z.left ↘ B₀) := ‹LocallyOfFiniteType Z.hom›
  have : LocallyOfFiniteType (X.left ↘ B₀) := ‹LocallyOfFiniteType X.hom›
  let f' : X ⟶ Z := Over.homMk f w
  have : Flat f'.left := ‹Flat f›
  have : LocallyOfFiniteType f'.left := ‹LocallyOfFiniteType f›
  have : PureRelativeDimension d f'.left := ‹PureRelativeDimension d f›
  suffices h : (qrrFlowGRRScheme X X.hom rfl) ∘ₗ (qrrFlowGRRPull hX hZ q hf d hp) =
      (Stacks.Chow.rationalChowMap C₀ X.hom Z.hom (fun n => n + (d : ℤ)) (fun n =>
        Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ X.hom Z.hom f w d hd n)) ∘ₗ
      (qrrFlowGRRScheme Z Z.hom rfl) from LinearMap.congr_fun h z
  refine DirectSum.linearMap_ext ℚ fun n => LinearMap.ext fun z => ?_
  refine (congrArg (⇑(qrrFlowGRRScheme X X.hom rfl)) (qrrFlowGRRPull_lof hX hZ q hf d hp n z)).trans ?_
  refine (qrrFlowGRRScheme_lof X _ _).trans ?_
  refine Eq.trans ?_ (congrArg (⇑(Stacks.Chow.rationalChowMap C₀ X.hom Z.hom (fun n => n + (d : ℤ))
    (fun n => Stacks.Chow.flatPullbackChowOfRelativeDimension C₀ X.hom Z.hom f w d hd n)))
      (qrrFlowGRRScheme_lof Z n z)).symm
  refine Eq.trans ?_ (Stacks.Chow.rationalChowMap_lof _ _ _ _ _ _ _).symm
  exact congrArg _ (pull_degree Z X f' d hd n hX hZ q hq hf hp z)

/-- The comparison of rational Chow groups commutes with flat pullback. -/
theorem qrrFlowGRRScheme_pull {X Z : Over B₀} [IsLocallyNoetherian X.left]
    [IsLocallyNoetherian Z.left] (sZ : Z.left ⟶ B₀) [LocallyOfFiniteType sZ] (eZ : Z.hom = sZ)
    (f : X.left ⟶ Z.left) [Flat f] [LocallyOfFiniteType f] (eX : X.hom = f ≫ sZ) (d : ℕ)
    [PureRelativeDimension d f] (hd : Stacks.AlgebraicGeometry.RelativeDimension f d)
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (q : StackOver.Hom (schemeOverStack X) (schemeOverStack Z)) (hq : q.left = schemeStackMap f)
    (hf : IsFlatMorphismDMStacks q.left) (hp : IsPureRelativeDimensionDMStacks q.left d)
    (z : CH[schemeOverStack Z]) :
    qrrFlowGRRScheme X (f ≫ sZ) eX (qrrFlowGRRPull hX hZ q hf d hp z) =
      SchemeGRR.flatPull C₀ sZ f d hd (qrrFlowGRRScheme Z sZ eZ z) := by
  rw [SchemeGRR.flatPull_eq_map]
  exact pull_total sZ eZ f d hd hX hZ q hq hf hp z _ eX rfl

end HodgeAtoms
