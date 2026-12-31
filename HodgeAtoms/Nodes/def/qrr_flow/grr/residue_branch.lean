module

public import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_mark
public import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_neighborhood
public import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_pullback
import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_cartier
import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_kernel_tensor
import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_ideal_rank
import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_epi
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DirectSum
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.BundleBaseChangeTwist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.pushout_legs

public section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry (relativeSingularIdeal IsAtWorstNodalOfRelativeDimensionOne)
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
namespace HodgeAtoms

local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

/-- Residue for a nodal family with its differential sequence, tested on a
pushout of two marked prestable families. Use the first branch to trivialize
the line at the node. -/
theorem qrrCoverResidue_branch {X V Z S T : Scheme.{0}} (p : X ⟶ V)
    [LocallyOfFinitePresentation p] (hf : IsAtWorstNodalOfRelativeDimensionOne p)
    (ω : X.Modules) (hω : IsFiniteLocallyFreeOfRank.{0,0,0} ω 1)
    (φ : Ω(p) ⟶ ω)
    (h : φ ≫ (Scheme.Modules.pullbackPushforwardAdjunction
      (relativeSingularIdeal p).subschemeι).unit.app ω = 0)
    (hex : (ShortComplex.mk φ _ h).ShortExact)
    (inc : Z ⟶ X) {n m : ℕ}
    (P : TauCeti.AlgebraicGeometry.PointedPrestableFamily S n)
    (Q : TauCeti.AlgebraicGeometry.PointedPrestableFamily T m)
    (i : Fin n) (j : Fin m) (e : S = Z) (f : T = Z)
    {C : Scheme.{0}} (a : C ⟶ X) (g : C ⟶ Z) (l : P.total ⟶ C) (r : Q.total ⟶ C)
    (pb : IsPullback a g p (inc ≫ p))
    (po : IsPushout (eqToHom e.symm ≫ P.marking i) (eqToHom f.symm ≫ Q.marking j) l r)
    (hl : l ≫ g = P.toBase ≫ eqToHom e) (hr : r ≫ g = Q.toBase ≫ eqToHom f)
    (hi : (eqToHom e.symm ≫ P.marking i) ≫ l ≫ a = inc) :
    Nonempty ((Scheme.Modules.pullback inc).obj ω ≅
      (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)) := by
  obtain ⟨hsep, hcl, hs, h₁, U, hU, hu⟩ := qrrCoverResidue_mark P i e
  obtain ⟨_, hcr, ht, h₂, _⟩ := qrrCoverResidue_mark Q j f
  have hclosed := (isClosedImmersion_of_isPushout_legs po).1
  obtain ⟨d,hd⟩ := qrrCoverBranchEpi p inc a g l r _ _ _ _ hs ht pb po hl hr hi
  have hz := qrrCoverResidue_singular p inc _
    (Stacks.Chow.isFiniteLocallyFreeOfRank_biprod _ _ 1 1) d
  obtain ⟨B,k,q,s,t,hq,hsep',hcl',hsq,hsk,hpb,d',hd'⟩ :=
    qrrCoverResidue_neighborhood p inc a g _ l _ hs hl hi pb hf hz U hU
  have := hω.isFiniteLocallyFree
  have : ω.IsQuasicoherent := Stacks.Chow.isQuasicoherent_of_isFiniteLocallyFree _
  obtain ⟨b,hb⟩ := qrrCoverResidue_pullback _ k t s hpb φ h hex
  let L := (Scheme.Modules.pullback k).obj ω
  have hL := Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback k ω 1
  obtain ⟨c⟩ := qrrCoverResidue_kernelTensor s L hL
  have epiIso {M N R : B.Modules} (b : M ⟶ N) [Epi b] (c : N ≅ R) : Epi (b ≫ c.hom) :=
    inferInstance
  have hbc := epiIso b c
  have he := qrrCoverResidue_cartier p k q s hsq t hpb d' _
    (qrrCoverResidue_idealRank q s hsq L hL) (b ≫ c.hom)
  obtain ⟨u⟩ := qrrCoverResidue_cancel q s hsq L he
  exact ⟨(Scheme.Modules.pullbackCongr hsk).symm.app ω ≪≫
    (Scheme.Modules.pullbackComp s k).symm.app ω ≪≫ u⟩

end HodgeAtoms
