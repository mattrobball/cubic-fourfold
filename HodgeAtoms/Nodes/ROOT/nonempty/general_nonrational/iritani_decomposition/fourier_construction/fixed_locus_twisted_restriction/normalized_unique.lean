module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_loop.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_rigid

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

open scoped MonObj

/-- Two normalized lifts of the same projected stable map action have the same marked domain loop. -/
theorem bigJFixed_normalized_unique {k : Type} [Field k] {r : ℕ}
    {Q M : StackOver (Spec (CommRingCat.of k))}
    (hM : IsDeligneMumford M.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack M) :
    let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
    let W := (groupSchemeActionProduct T.X Q).X
    ∀ (w : St Q.X ⟶ St W),
      w.vcomp (actFst (G := T.X) Q.toBase) = Q.toBase.vcomp (schemeStackMap (MonObj.one (X := T.X)).left) →
      w.vcomp (groupSchemeActionProjectionPseudofunctor T.X Q) =
        Pseudofunctor.StrongTrans.id (St Q.X) →
    ∀ {B Z : SchPseudofunctor.{0}}
      (p : St M.X ⟶ B) (_hp : ∀ V, (F(p,V)).Faithful)
      (pr act : Z ⟶ St M.X) (u : pr ≫ p ≅ act ≫ p)
      (j : St W ⟶ Z) (τ : St W ⟶ St M.X) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
      (ea' : j ≫ act ≅ τ) (l l' : τ ≫ p ≅ τ ≫ p),
    bigJFixed_normalized_loop p pr act u j τ ep ea w l →
    bigJFixed_normalized_loop p pr act u j τ ep ea' w l' → l = l' := by
  intro T W w hw hw' B Z p hp pr act u j τ ep ea ea' l l' h h'
  obtain ⟨h₀,hl⟩ := (bigJFixed_normalized_loop_iff ..).mp h
  obtain ⟨h₀',hl'⟩ := (bigJFixed_normalized_loop_iff ..).mp h'
  have idc (m : τ ≫ p ≅ τ ≫ p) :
      (ρ_ (τ ≫ p)).symm ≪≫ whiskerRightIso m (𝟙 B) = m ≪≫ (ρ_ _).symm := by
    apply Iso.ext
    ext V x
    change 𝟙 _ ≫ cellAt m.hom V x = cellAt m.hom V x ≫ 𝟙 _
    erw [Category.id_comp,Category.comp_id]
  have d := (hl (τ ≫ p) (𝟙 B) (ρ_ _).symm l).mpr (idc l)
  have d' := (hl' (τ ≫ p) (𝟙 B) (ρ_ _).symm l').mpr (idc l')
  have ht := (bigJFixed_domain_loop_unit p pr act u j τ ep ea l d w).mp h₀
  have hu := bigJFixed_prefix_rigid (r := r) (Q := Q) hM hSep w hw hw'
    p hp pr act u j τ ep ea _ _ _ l' ht h₀' ⟨ea',d'⟩
  have he := (hl _ _ _ l').mp hu
  rw [idc] at he
  have he' := congrArg (fun z => z ≪≫ (ρ_ (τ ≫ p))) he
  simpa using he'.symm

end HodgeAtoms.Stack
