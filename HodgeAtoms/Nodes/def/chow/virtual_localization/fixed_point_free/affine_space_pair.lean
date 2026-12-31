module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- The structure map of the affine space `Spec (MvPolynomial (Fin l) k)` over a field `k`. -/
noncomputable abbrev affSpaceMap (k : Type u) [Field k] (l : ℕ) :
    Spec (CommRingCat.of (MvPolynomial (Fin l) k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin l) k))

/-- The affine space over a field is separated of finite type. -/
theorem affineSpaceStack_dm (k : Type u) [Field k] (l : ℕ) :
    IsSeparatedDMFiniteType (affineSpaceStack k l) := by
  have hsep : IsSeparated (affSpaceMap k l) := inferInstance
  have hlf : LocallyOfFiniteType (affSpaceMap k l) := by
    have h : RingHom.FiniteType (MvPolynomial.C : k →+* MvPolynomial (Fin l) k) :=
      RingHom.finiteType_algebraMap.mpr inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin l) k))).mpr h
  have hqc : QuasiCompact (affSpaceMap k l) := by
    rw [affSpaceMap, quasiCompact_iff_compactSpace]
    infer_instance
  have hsepI : IsSeparated (Over.mk (affSpaceMap k l)).hom := hsep
  have hlfI : LocallyOfFiniteType (Over.mk (affSpaceMap k l)).hom := hlf
  have hqcI : QuasiCompact (Over.mk (affSpaceMap k l)).hom := hqc
  rw [affineSpaceStack_eq]
  exact schemeStackOver_dm_ft (Over.mk (affSpaceMap k l))

/-- The scheme `S ×_k A^l`, as the fibre product over the affine space. -/
noncomputable abbrev affSpacePair (k : Type u) [Field k]
    (S : Over (Spec (CommRingCat.of k))) (l : ℕ) : Scheme.{u} :=
  Limits.pullback S.hom (affSpaceMap k l)

/-- The structure map of `S ×_k A^l` over `Spec k`. -/
noncomputable abbrev affSpacePairToBase (k : Type u) [Field k]
    (S : Over (Spec (CommRingCat.of k))) (l : ℕ) :
    affSpacePair k S l ⟶ Spec (CommRingCat.of k) :=
  Limits.pullback.snd S.hom (affSpaceMap k l) ≫ affSpaceMap k l

/-- `S ×_k A^l` is separated over `Spec k`. -/
theorem affSpacePair_isSeparated (k : Type u) [Field k]
    (S : Over (Spec (CommRingCat.of k))) [IsSeparated S.hom] (l : ℕ) :
    IsSeparated (affSpacePairToBase k S l) := by
  have h1 : IsSeparated (Limits.pullback.snd S.hom (affSpaceMap k l) :
      affSpacePair k S l ⟶ Spec _) := inferInstance
  have h2 : IsSeparated (affSpaceMap k l) := inferInstance
  exact MorphismProperty.comp_mem _ _ _ h1 h2

/-- `S ×_k A^l` is locally of finite type over `Spec k`. -/
theorem affSpacePair_locallyOfFiniteType (k : Type u) [Field k]
    (S : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType S.hom] (l : ℕ) :
    LocallyOfFiniteType (affSpacePairToBase k S l) := by
  have h1 : LocallyOfFiniteType (Limits.pullback.snd S.hom (affSpaceMap k l) :
      affSpacePair k S l ⟶ Spec _) := inferInstance
  have h2 : LocallyOfFiniteType (affSpaceMap k l) := by
    have h : RingHom.FiniteType (MvPolynomial.C : k →+* MvPolynomial (Fin l) k) :=
      RingHom.finiteType_algebraMap.mpr inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
      (φ := CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin l) k))).mpr h
  exact MorphismProperty.comp_mem _ _ _ h1 h2

/-- `S ×_k A^l` is quasi-compact over `Spec k`. -/
theorem affSpacePair_quasiCompact (k : Type u) [Field k]
    (S : Over (Spec (CommRingCat.of k))) [QuasiCompact S.hom] (l : ℕ) :
    QuasiCompact (affSpacePairToBase k S l) := by
  have h1 : QuasiCompact (Limits.pullback.snd S.hom (affSpaceMap k l) :
      affSpacePair k S l ⟶ Spec _) := inferInstance
  have h2 : QuasiCompact (affSpaceMap k l) := by
    rw [affSpaceMap, quasiCompact_iff_compactSpace]
    infer_instance
  exact MorphismProperty.comp_mem _ _ _ h1 h2

/-- The stack `S ×_k A^l` viewed over `Spec k` is a separated finite-type DM stack. -/
theorem affSpacePair_isSeparatedDMFiniteType (k : Type u) [Field k]
    (S : Over (Spec (CommRingCat.of k))) [IsSeparated S.hom] [LocallyOfFiniteType S.hom]
    [QuasiCompact S.hom] (l : ℕ) :
    let X : StackOver (Spec (CommRingCat.of k)) :=
      ⟨schemeStack (affSpacePair k S l), schemeStackMap (affSpacePairToBase k S l)⟩
    IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
  haveI : IsSeparated (Over.mk (affSpacePairToBase k S l)).hom :=
    affSpacePair_isSeparated k S l
  haveI : LocallyOfFiniteType (Over.mk (affSpacePairToBase k S l)).hom :=
    affSpacePair_locallyOfFiniteType k S l
  haveI : QuasiCompact (Over.mk (affSpacePairToBase k S l)).hom :=
    affSpacePair_quasiCompact k S l
  exact schemeStackOver_dm_ft (Over.mk (affSpacePairToBase k S l))

end HodgeAtoms.Stack
