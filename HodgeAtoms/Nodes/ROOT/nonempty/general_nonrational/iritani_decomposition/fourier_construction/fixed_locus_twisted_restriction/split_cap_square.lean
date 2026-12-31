module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_eval_transport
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
local notation "Cell(" a "," b ")" => @Iso _ Pseudofunctor.StrongTrans.homCategory a b

/-- On the common presentation the actual fixed inclusion and the
ordered tower map form the same square as on the split open part. -/
theorem Split.capSquare (b : Split part)
    {F : StackOver S} (f : StackOver.Hom F R)
    (hf : fixed.Z = F ∧ HEq fixed.ι f)
    (q : StackOver.Hom (part.D.toStackOver (OnBase a.X)) F) (hq : HEq b.q q)
    {G : StackOver S} (cov : StackOver.Hom G (part.D.toStackOver (OnBase a.X)))
    (g : StackOver.Hom G F) (inc : StackOver.Hom G (OnBase a.X))
    (si : Cell(cov.left.vcomp (part.D.inclusionOver (OnBase a.X)).left,inc.left))
    (sg : Cell(cov.left.vcomp q.left,g.left)) :
    Nonempty Cell(g.left.vcomp f.left,inc.left.vcomp π₀.left) := by
  refine ⟨?_⟩
  obtain ⟨hZ,hf⟩ := hf
  subst F
  cases eq_of_heq hf
  cases eq_of_heq hq
  exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) sg.symm fixed.ι.left ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) cov.left b.q.left fixed.ι.left ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) cov.left b.comm.some ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) cov.left
      (part.D.inclusionOver (OnBase a.X)).left π₀.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) si π₀.left

end HodgeAtoms.BigJAssembly
