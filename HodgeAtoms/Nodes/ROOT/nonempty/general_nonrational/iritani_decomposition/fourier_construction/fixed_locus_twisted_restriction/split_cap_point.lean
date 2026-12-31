module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_connected
import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.def.chow.equivariant_chow_chern_class.transport
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "S" => Spec (CommRingCat.of ℂ)
variable {r : Request} {a : Tower r} {R : StackOver S} {c : ConnectedComponents (StackPoints R.X)}
  {fixed : Fixed R c} {π₀ : StackOver.Hom (OnBase a.X) R} {part : Part a fixed π₀}

/-- A presentation of the split ordering cover has a geometric point. -/
theorem Split.capPoint (b : Split part)
    {G : StackOver S} (cov : StackOver.Hom G (part.D.toStackOver (OnBase a.X)))
    (ce : cov.left.IsFiberwiseEquiv) : Nonempty (GeometricPoint G.X) := by
  let : Nonempty b.I := b.ne
  let : Nonempty (StackPoints fixed.Z.X) := (bigJFixed_cap_connected fixed.hi).toNonempty
  obtain ⟨v,_⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv cov ce
  exact nonempty_geometricPoint_of_hom v.left
    (bigJFixed_split_point b.q b.I b.b b.surj b.rep b.triv)

end HodgeAtoms.BigJAssembly
