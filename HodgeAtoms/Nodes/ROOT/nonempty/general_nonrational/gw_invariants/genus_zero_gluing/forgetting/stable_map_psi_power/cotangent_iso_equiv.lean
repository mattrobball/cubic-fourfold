module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.property_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms

namespace HodgeAtoms.Stack

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Marked cotangent lines of two presentations of the same curve that differ by an
equivalence of their curve stacks are isomorphic: if `φ : U ⟶ U'` is a fiberwise
equivalence carrying the projection `π` of `U` to the projection `π'` of `U'` (a 2-cell
`φ ≫ π' ≅ π`) and the marked section `σ` of `U` to the marked section `σ'` of `U'` (a 2-cell
`σ ≫ φ ≅ σ'`), then the pullbacks of the relative differentials along the marked sections
are isomorphic modules. Base change along the cartesian square of `φ` and `π`, then
composition of module pullbacks. -/
theorem markedCotangentIsoOfEquiv {M U U' : StackInGroupoids.{u}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hU' : IsDeligneMumford U')
    (π : StackInGroupoids.Hom U M) (π' : StackInGroupoids.Hom U' M)
    (σ : StackInGroupoids.Hom M U) (σ' : StackInGroupoids.Hom M U')
    (φ : StackInGroupoids.Hom U U') (hφ : φ.IsFiberwiseEquiv)
    (eπ : Cell(U, M; Pseudofunctor.StrongTrans.vcomp φ π',
      Pseudofunctor.StrongTrans.vcomp π (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor)))
    (eσ : Cell(M, U'; Pseudofunctor.StrongTrans.vcomp σ φ, σ')) :
    Nonempty (dmModulePullbackObj hU hM σ
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism π hM hU).structureMap).1 ≅
      dmModulePullbackObj hU' hM σ'
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism π' hM hU').structureMap).1) := by
  have hcart : IsTwoCartesian φ π π'
      (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) :=
    isTwoCartesian_of_isFiberwiseEquiv hφ
      (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id M)
      eπ.hom.as
      (fun U => ⟨eπ.inv.as.app U,
        congrArg (fun m => m.as.app U) eπ.hom_inv_id,
        congrArg (fun m => m.as.app U) eπ.inv_hom_id⟩)
  obtain ⟨eΩ, -⟩ :=
    (dmRelativeDifferentialBaseChange hM hU' hM hU π' π
      (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor)
      φ hcart).exists
  rw [dmModulePullback_def] at eΩ
  have stepA : dmModulePullbackObj hU hM σ
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism π hM hU).structureMap).1 ≅
      dmModulePullbackObj hU hM σ
        (dmModulePullbackObj hU' hU φ
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism π' hM hU').structureMap).1) := by
    have h := (dmModulePullback σ hU hM).mapIso eΩ.symm
    rwa [dmModulePullback_def] at h
  exact ⟨stepA.trans ((dmModulePullbackCompIso hU' hU hM φ σ
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism π' hM hU').structureMap).1).symm.trans
    (dmModulePullbackTwoIso hU' hM eσ
      (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism π' hM hU').structureMap).1))⟩

end HodgeAtoms.Stack
