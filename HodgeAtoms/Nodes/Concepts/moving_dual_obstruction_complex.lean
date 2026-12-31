module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

public noncomputable section

open CategoryTheory Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- Take the dual of the two-term complex on the complementary images. -/
@[blueprint "moving_dual_obstruction_complex"]
def movingDualObstructionComplex {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) {N Z : SheafOfModules.{u} (ringCatSheaf R)}
    (d : N ⟶ Z) (pN : N ⟶ N) (pZ : Z ⟶ Z) (h : d ≫ pZ = pN ≫ d) :
    CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ := by
  let sq : Arrow.mk (𝟙 N - pN) ⟶ Arrow.mk (𝟙 Z - pZ) :=
    Arrow.homMk' d d (by simp [Preadditive.comp_sub, Preadditive.sub_comp, h])
  let K := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
    (image.map sq) (by decide)
  exact (sheafCochainDual R).obj (op K)

end HodgeAtoms
