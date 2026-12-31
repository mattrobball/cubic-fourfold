module

public import TauCeti.AlgebraicGeometry.GroupScheme.Kernel
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import TauCeti.CategoryTheory.Comma.Over
import Mathlib.Topology.Connected.Clopen

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace HodgeAtoms.Stack

universe u

/-- The commutator factors through the separated étale kernel and agrees with the identity
on a nonempty clopen subscheme of the preconnected product, hence everywhere. -/
theorem isCommMonObj_of_etale_kernel {S : Scheme.{u}} [Nonempty S] {G H : Grp (Over S)}
    (f : G ⟶ H) [IsCommMonObj H.X] [PreconnectedSpace (G.X ⊗ G.X).left]
    [Etale (kernel f).X.hom] [IsSeparated (kernel f).X.hom] :
    IsCommMonObj G.X := by
  have hk : GrpObj.commutator G.X ≫ f.hom.hom = 1 := by
    let φ := IsMonHom.monoidHom f.hom.hom (G.X ⊗ G.X)
    change φ (GrpObj.commutator G.X) = 1
    rw [GrpObj.commutator, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_comm (φ (fst G.X G.X)) (φ (snd G.X G.X)), mul_inv_cancel_right, mul_inv_cancel]
  let c : G.X ⊗ G.X ⟶ (kernel f).X := TauCeti.GroupScheme.kernelLift (f := f) _ hk
  have hc : c ≫ (kernel.ι f).hom.hom = GrpObj.commutator G.X :=
    TauCeti.GroupScheme.kernelLift_ι (f := f) _ hk
  let e : Over.mk (𝟙 S) ⟶ G.X := 1
  have he : lift e e ≫ c = lift e e ≫ (1 : G.X ⊗ G.X ⟶ (kernel f).X) := by
    apply TauCeti.GroupScheme.kernel_hom_ext (f := f)
    rw [Category.assoc, hc, GrpObj.lift_commutator_eq_mul_mul_inv_inv,
      comp_one, one_comp, mul_inv_cancel_right, mul_inv_cancel]
  let i := equalizer.ι c 1
  have hcl : IsClopen (Set.range i.left) :=
    ⟨i.left.isClosedEmbedding.isClosed_range, i.left.isOpenEmbedding.isOpen_range⟩
  obtain ⟨s⟩ := ‹Nonempty S›
  have hn : (Set.range i.left).Nonempty :=
    ⟨_, (equalizer.lift (lift e e) he).left s, rfl⟩
  have : Epi i.left.base := (TopCat.epi_iff_surjective _).2
    (Set.range_eq_univ.mp (hcl.eq_univ hn))
  have : IsIso i.left := IsOpenImmersion.isIso i.left
  have : IsIso i := Over.isIso_of_isIso_left i
  have h : c = 1 := (cancel_epi i).mp (equalizer.condition c 1)
  apply isCommMonObj_iff_commutator_eq_toUnit_η.mpr
  rw [← hc, h, one_comp, Hom.one_def]

end HodgeAtoms.Stack
