module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreCharacter_continuous
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter

public noncomputable section

namespace HodgeAtoms

/-- The fibre character composed with the one-parameter subgroup `s ↦ (s^a, s^b)` is the
character `s ↦ s^(a - k b)`. -/
theorem seidelFibreCharacter_comp_loopCocharacter (k a b : ℤ) :
    (seidelFibreCharacter k).comp (loopCocharacter a b) = zpowGroupHom (a - k * b) := by
  ext s
  simp only [MonoidHom.comp_apply, seidelFibreCharacter_apply]
  have h1 : loopCocharacter a b s true = s ^ a := rfl
  have h2 : loopCocharacter a b s false = s ^ b := rfl
  rw [h1, h2, ← zpow_mul, ← zpow_add]
  congr 1
  ring_nf
  rfl

/-- The untwisted fibre character composed with the one-parameter subgroup `s ↦ (s^c, s^b)` is the
character `s ↦ s^c`. -/
theorem seidelFibreCharacter_zero_comp_loopCocharacter (c b : ℤ) :
    (seidelFibreCharacter 0).comp (loopCocharacter c b) = zpowGroupHom c := by
  ext s
  simp only [MonoidHom.comp_apply, seidelFibreCharacter_apply]
  have h1 : loopCocharacter c b s true = s ^ c := rfl
  have h2 : loopCocharacter c b s false = s ^ b := rfl
  rw [h1, h2, neg_zero, zpow_zero, mul_one]
  rfl

end HodgeAtoms
