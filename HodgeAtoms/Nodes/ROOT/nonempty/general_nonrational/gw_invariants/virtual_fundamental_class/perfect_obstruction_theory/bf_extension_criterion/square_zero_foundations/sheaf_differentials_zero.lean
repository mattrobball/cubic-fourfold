module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

public section

open CategoryTheory

namespace HodgeAtoms

universe u v w

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {S R : Sheaf J CommRingCat.{u}}

omit [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
private theorem sheafOfModules_eq_zero_of_locally
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) {U : C}
    (x : M.val.obj (Opposite.op U)) (T : Sieve U) (hT : T ∈ J U)
    (hx : ∀ ⦃V : C⦄ (f : V ⟶ U), T f → M.val.map f.op x = 0) : x = 0 := by
  have hsep : Presieve.IsSeparated J (M.val.presheaf ⋙ forget AddCommGrpCat.{u}) := by
    apply Presieve.IsSheaf.isSeparated
    rw [← isSheaf_iff_isSheaf_of_type]
    exact ((sheafCompose J (forget AddCommGrpCat.{u})).obj ⟨M.val.presheaf, M.isSheaf⟩).property
  refine (hsep T hT).ext fun V f hf => ?_
  change M.val.map f.op x = M.val.map f.op 0
  rw [hx f hf, map_zero]

/-- The sheaf of relative Kähler differentials of a locally surjective morphism of
sheaves of commutative rings is zero (sheaf form of
`KaehlerDifferential.subsingleton_of_surjective`). -/
@[blueprint "sheaf_differentials_zero_of_locally_surjective"]
theorem sheafDifferentialPair_isZero_of_isLocallySurjective (α : S ⟶ R)
    (h : Sheaf.IsLocallySurjective α) :
    Limits.IsZero (sheafDifferentialPair α).1 := by
  have key : ∀ (X : Cᵒᵖ) (r : _), (sheafDifferentialPair α).2.d (X := X) r = 0 := by
    intro X r
    refine sheafOfModules_eq_zero_of_locally _ _ _ (Presheaf.imageSieve_mem J α.hom r) ?_
    rintro V f ⟨t, ht⟩
    rw [← PresheafOfModulesOfCommRing.Derivation.d_map]
    exact (congrArg (fun y => (sheafDifferentialPair α).2.d (X := Opposite.op V) y) ht.symm).trans
      (PresheafOfModulesOfCommRing.Derivation'.d_app _ t)
  rw [Limits.IsZero.iff_id_eq_zero]
  apply (sheafDifferentialPair_universal α _).1
  ext X r
  simp [key]

end HodgeAtoms
