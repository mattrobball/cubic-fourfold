module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.TowerStep
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UnramifiedLocusBaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Basic
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSource.PolynomialGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.two_fibre_product_lift_fst_snd_etale

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Around a point where the comparison of centres is étale, a Cartesian map between smooth
ambient charts of the same relative dimension is étale on an integral affine open. -/
theorem coneSpecialization_integralEtale {X Y Z T B : Scheme.{0}}
    (i : Z ⟶ X) (j : T ⟶ Y) (p : X ⟶ Y) (q : Z ⟶ T)
    (b : Y ⟶ B) (d : ℕ) [Stacks.AlgebraicGeometry.IsNormal B] [IsLocallyNoetherian B]
    [SmoothOfRelativeDimension d b] [SmoothOfRelativeDimension d (p ≫ b)]
    [Etale q] (sq : IsPullback i q p j) (z : Z) :
    ∃ U : X.Opens, i z ∈ U ∧ IsAffineOpen U ∧ IsIntegral U ∧ Etale (U.ι ≫ p) := by
  have : Smooth (p ≫ b) := SmoothOfRelativeDimension.smooth d _
  have : LocallyOfFiniteType p := locallyOfFiniteType_of_comp p b
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (p ≫ b)
  have : Stacks.AlgebraicGeometry.IsNormal X := isNormal_of_smooth (p ≫ b)
  have hq : EtaleAt q z := (etaleAt_iff_exists_open _ _).mpr ⟨⊤, trivial, inferInstance⟩
  have hp := (unramifiedAt_isPullback_iff sq z).mp
    ((etaleAt_iff_smoothAt_and_unramifiedAt q z).mp hq).2
  let V : X.Opens := ⟨{y | UnramifiedAt p y}, isOpen_setOf_unramifiedAt p⟩
  obtain ⟨W, hw, hW⟩ := GoodNeighbourhood.exists_isIntegral_opens_of_isNormal X (i z)
  obtain ⟨_, ⟨U, hu, rfl⟩, hz, le⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show i z ∈ V ⊓ W from ⟨hp, hw⟩) (V ⊓ W).isOpen
  let U : X.Opens := U
  have : Nonempty U := ⟨⟨i z, hz⟩⟩
  refine ⟨U, hz, hu, isIntegral_of_isOpenImmersion (X.homOfLE (show U ≤ W from le.trans inf_le_right)), ?_⟩
  have h := unramified_ι_comp_of_forall_unramifiedAt p U fun _ hy => (le hy).1
  obtain ⟨ht, hf⟩ := (unramified_iff_locallyOfFiniteType_and_formallyUnramified _).mp h
  have : SmoothOfRelativeDimension d (U.ι ≫ p ≫ b) :=
    Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp d U.ι (p ≫ b)
  have : TauCeti.AlgebraicGeometry.Unramified (U.ι ≫ p) := (TauCeti.AlgebraicGeometry.unramified_iff _).mpr ⟨ht, hf⟩
  exact scheme_etale_of_unramified_of_smooth_equal_relDim d (U.ι ≫ p) (U.ι ≫ p ≫ b) b
    (Category.assoc _ _ _)

end HodgeAtoms.Stack
