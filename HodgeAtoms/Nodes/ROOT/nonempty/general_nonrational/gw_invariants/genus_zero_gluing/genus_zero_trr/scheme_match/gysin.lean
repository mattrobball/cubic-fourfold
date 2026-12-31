module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.SmoothIntersectionProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RealizationCorrespondenceClass
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CycleClassWeilThree
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinTransversal
import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClass
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.RegularImmersionFactorSelfIntersection
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.CompositeCommuting

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

namespace HodgeAtoms

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "ψ(" Z ", " n ")" => AddMonoidHom.comp
  (AddEquiv.toAddMonoidHom (tauCeti_chowEquiv (X := Comma.left Z) (Comma.hom Z) n))
  (chowGroupSchemeStackHom ℂ (Comma.left Z) n)

/-- An equality of rational classes read through an isomorphism of the target group. -/
theorem trrRational_transfer {A A' B B' D S : Type*} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] [AddCommGroup D] [AddCommGroup S]
    (e : A ≃+ B) (s : S →+ A) (Γ : B' →+ B) (e' : A' →+ B') (s' : D →+ A')
    (w : ℚ ⊗[ℤ] S) (z : ℚ ⊗[ℤ] D)
    (h : s.toIntLinearMap.baseChange ℚ w =
      (e.symm.toAddMonoidHom.comp (Γ.comp e')).toIntLinearMap.baseChange ℚ
        (s'.toIntLinearMap.baseChange ℚ z)) :
    (e.toAddMonoidHom.comp s).toIntLinearMap.baseChange ℚ w =
      Γ.toIntLinearMap.baseChange ℚ ((e'.comp s').toIntLinearMap.baseChange ℚ z) := by
  have k := congrArg (e.toAddMonoidHom.toIntLinearMap.lTensor ℚ) h
  refine (trrRational_comp _ _ _).trans (k.trans ?_)
  refine (trrRational_square e.toAddMonoidHom (e.symm.toAddMonoidHom.comp (Γ.comp e')) Γ e'
    (fun a => e.apply_symm_apply _) (s'.toIntLinearMap.lTensor ℚ z)).trans ?_
  exact congrArg _ (trrRational_comp e' s' z).symm

/-- The Chow groups of a smooth scheme of pure dimension m over the complex numbers vanish in
negative dimensions and in dimensions above m, also over the rational numbers. -/
theorem trrChow_range {X : Scheme.{0}} (p : X ⟶ (C₀).S) [LocallyOfFiniteType p] [Smooth p] {m : ℕ}
    (hm : Stacks.AlgebraicGeometry.RelativeDimension p m) {n : ℤ} (hn : ¬ (0 ≤ n ∧ n ≤ m))
    (x y : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ p n) : x = y := by
  have : Subsingleton (Stacks.Chow.chowGroup C₀ p n) := by
    by_cases h : n < 0
    · exact Stacks.WeilDeRham.subsingleton_chowGroup_field_of_neg ℂ p h
    · have : Subsingleton (Stacks.Chow.codimensionChowGroup ℂ p ((m : ℤ) - n)) :=
        Stacks.Chow.subsingleton_codimensionChowGroup_of_neg ℂ p (by omega)
      exact (Stacks.Chow.chowGroupToCodimension_injective_of_relativeDimension p hm
        (m := n) (c := (m : ℤ) - n) (by omega)).subsingleton
  have zero (x : ℚ ⊗[ℤ] Stacks.Chow.chowGroup C₀ p n) : x = 0 := by
    induction x with
    | tmul q g => rw [Subsingleton.elim g 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [zero x, zero y]

/-- The comparison of rational Chow groups of a scheme stack and of the scheme, read in an
equal degree. -/
theorem trrScheme_reindex (X : Over S₀) [IsLocallyNoetherian X.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType (X.left ↘ S₀)]
    {A : Type*} [AddCommGroup A] {n k : ℤ} (h : n = k)
    (G : A →+ Stacks.Chow.chowGroup C₀ X.hom n) (y : ℚ ⊗[ℤ] A)
    (z : rationalChowGroup (schemeOverStack X).X n)
    (e : ψ(X, k).toIntLinearMap.baseChange ℚ (rationalChowReindex (X := (schemeOverStack X).X) h z) =
      ((Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom h).toAddMonoidHom.comp
        G).toIntLinearMap.baseChange ℚ y) :
    ψ(X, n).toIntLinearMap.baseChange ℚ z = G.toIntLinearMap.baseChange ℚ y := by
  subst h
  have h₀ : (Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom (rfl : n = n)).toAddMonoidHom.comp G = G :=
    AddMonoidHom.ext fun x => Stacks.Chow.chowGroupDegreeEquiv_self C₀ X.hom rfl (G x)
  have h₁ : rationalChowReindex (X := (schemeOverStack X).X) (rfl : n = n) z = z :=
    rationalChowReindex_rfl z
  rw [h₀, h₁] at e
  exact e

/-- For a regular closed immersion of smooth projective varieties the refined Gysin map of the
associated stacks at the identity is the Gysin map of Chow groups of schemes, in every degree. -/
@[blueprint "HodgeAtoms.trrScheme_gysin"]
theorem trrScheme_gysin (X X' : Over S₀)
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType (X.left ↘ S₀)]
    [AlgebraicGeometry.IsIntegral X'.left] [IsLocallyNoetherian X'.left] [IsProjective X'.hom]
    [LocallyOfFiniteType X'.hom] [LocallyOfFiniteType (X'.left ↘ S₀)]
    (m m' : ℕ) [SmoothOfRelativeDimension m X.hom] [SmoothOfRelativeDimension m' X'.hom]
    [Smooth X.hom] [Smooth X'.hom] (f : X ⟶ X') [LocallyOfFiniteType f.left]
    (d : ℕ) (hd : m + d = m')
    (hX : IsSeparatedDMFiniteType (schemeOverStack X))
    (hY : IsSeparatedDMFiniteType (schemeOverStack X'))
    (i : StackOver.Hom (schemeOverStack X) (schemeOverStack X'))
    (hi : i.left = schemeStackMap f.left)
    (hreg : IsStackRegularClosedImmersionOfCodimension d i.left) :
    let t : StackOver.Hom (schemeOverStack X') (schemeOverStack X') := 𝟙 (schemeOverStack X').toOver
    let W := StackOver.twoFibreProduct t i
    let hW := twoFibreProduct_dmFiniteType hX hY hY i t
    let p : StackOver.Hom W (schemeOverStack X) := StackOver.twoFibreProductSnd t i
    ∀ (hp : IsProperMorphismDMStacks hW hX p) (n : ℤ)
      (z : rationalChowGroup (schemeOverStack X').X n),
      ψ(X, n - (d : ℤ)).toIntLinearMap.baseChange ℚ
          (chowProperPushforward ℂ _ hW hX p hp (refinedGysin hX hY hY i t d hreg n z)) =
        (Stacks.Chow.smoothGysinChow C₀ X.hom X'.hom (Over.w f) d n).toIntLinearMap.baseChange ℚ
          (ψ(X', n).toIntLinearMap.baseChange ℚ z) := by
  intro t W hW p hp n z
  have dX := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension m X.hom
  have dY := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension m' X'.hom
  by_cases hn : 0 ≤ n - (d : ℤ) ∧ n - (d : ℤ) ≤ m
  swap
  · exact trrChow_range X.hom dX hn _ _
  obtain ⟨k', rfl⟩ : ∃ k' : ℕ, n = k' := ⟨n.toNat, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k' : ℤ) - d = k := ⟨((k' : ℤ) - d).toNat, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, k + c = m := ⟨m - k, by omega⟩
  let G := Stacks.Chow.smoothGysinChow C₀ X.hom X'.hom (Over.w f) d k'
  let Γ : Stacks.Chow.chowGroup C₀ X'.hom k' →+ Stacks.Chow.chowGroup C₀ X.hom k :=
    (Stacks.Chow.chowGroupDegreeEquiv C₀ X.hom hk).toAddMonoidHom.comp G
  let γ := (tauCeti_chowEquiv (X := X.left) X.hom k).symm.toAddMonoidHom.comp
    (Γ.comp (tauCeti_chowEquiv (X := X'.left) X'.hom k').toAddMonoidHom)
  have hγ (a) : Stacks.WeilCohomology.chowGroupToCodimension X.hom k c
      (tauCeti_chowEquiv (X := X.left) X.hom k (γ a)) =
      Stacks.Chow.codimensionGysin X.hom X'.hom (Over.w f) c
        (Stacks.WeilCohomology.chowGroupToCodimension X'.hom k' c
          (tauCeti_chowEquiv (X := X'.left) X'.hom k' a)) := by
    refine (congrArg _ ((tauCeti_chowEquiv (X := X.left) X.hom k).apply_symm_apply _)).trans ?_
    refine (Stacks.WeilCohomology.WeilData.chowGroupToCodimension_chowGroupDegreeEquiv
      X.left X.hom hk c _).trans ?_
    exact trrChow_gysin X.hom X'.hom (Over.w f) dX dY k' c d (by omega) (by omega) _
  have h := bigJFixed_scheme_gysin X X' m m' f c k k' (by omega) (by omega) γ hγ d hd hX hY i hi
    hreg hp z
  exact trrScheme_reindex X hk G (ψ(X', (k' : ℤ)).toIntLinearMap.baseChange ℚ z) _
    (trrRational_transfer (tauCeti_chowEquiv (X := X.left) X.hom k)
      (chowGroupSchemeStackHom ℂ X.left k) Γ
      (tauCeti_chowEquiv (X := X'.left) X'.hom k').toAddMonoidHom
      (chowGroupSchemeStackHom ℂ X'.left k') _ z h)

end HodgeAtoms
