module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring

/-!
# The structure presheaf of `X_et` is a sheaf, and the two structure sheaves agree,
for any pseudofunctor `X` on schemes (no groupoid or Deligne-Mumford hypothesis)
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For any pseudofunctor `X` on schemes, the structure presheaf `(V, v) ↦ Γ(V, O_V)` is a
sheaf for the étale topology of `X_et`. -/
theorem structurePresheaf_isSheaf_gen (X : SchPseudofunctor.{u}) :
    Presheaf.IsSheaf (etaleTopology X)
      (structurePresheaf X ⋙ forget₂ CommRingCat RingCat) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget
    (J := etaleTopology X)
    (P' := structurePresheaf X ⋙ forget₂ CommRingCat RingCat)
    (s := forget RingCat)).2
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type, etaleTopology, Precoverage.isSheaf_toGrothendieck_iff]
  intro V W f R hR
  exact structurePresheaf_etaleCoverDescent X f R hR

/-- For any pseudofunctor `X` on schemes, the underlying sheaf of rings of the sheaf of
commutative rings `structureSheafCommRing X` is isomorphic to the ring-valued structure sheaf
`structureSheaf X`. -/
def structureSheafComparison_gen (X : SchPseudofunctor.{u}) :
    (sheafCompose (etaleTopology X)
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
      (structureSheafCommRing X) ≅ structureSheaf X := by
  have hc : Presheaf.IsSheaf (etaleTopology X) (structurePresheaf X) :=
    Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X) _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) (structurePresheaf_isSheaf_gen X)
  let ic := CategoryTheory.isoSheafify (etaleTopology X) hc
  let ir := CategoryTheory.isoSheafify (etaleTopology X) (structurePresheaf_isSheaf_gen X)
  let mid : Sheaf (etaleTopology X) RingCat.{u + 1} :=
    ⟨_, structurePresheaf_isSheaf_gen X⟩
  let a : (sheafCompose (etaleTopology X)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
      (structureSheafCommRing X) ≅ mid := ObjectProperty.isoMk _
    (((Functor.whiskeringRight _ _ _).obj (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).mapIso
      ic).symm
  let b : mid ≅ structureSheaf X := ObjectProperty.isoMk _ ir
  exact a ≪≫ b

end HodgeAtoms.Stack
