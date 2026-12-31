module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.section_smul_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- A loop on a marked line has at most one scalar, independently of the representative. -/
theorem bigJFixed_survivor_scalar {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (L M : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
    (h : IsPrestableMarkedCotangentRepresentation i hG hS M) (e : L.carrier ≅ M.carrier)
    (R : CommRingCat.{0}) (y : Family n (Spec R)) (r s : Γ(Spec R, ⊤)) :
    let z : (markedCurveStack n).CoGrothendieck := ⟨Spec R,y⟩
    ∀ (ω : z ⟶ z),
    (∀ t : L.carrier.val.obj (op z), L.carrier.val.map ω.op t = gammaSmul' L r t) →
    (∀ t : M.carrier.val.obj (op z), M.carrier.val.map ω.op t = gammaSmul' M s t) → r = s := by
  intro z ω hr hs
  let F := ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom
  let C := F.obj (M.carrier.val.obj (op z))
  let : Module.Invertible R C := bigJFixed_line_invertible i hG hS M h R y
  have eq : (Scheme.ΓSpecIso R).hom r = (Scheme.ΓSpecIso R).hom s := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := C) (M := R)
    intro t
    refine (ModuleCat.restrictScalars.smul_def (Scheme.ΓSpecIso R).inv.hom (M := M.carrier.val.obj (op z)) _ t).trans (Eq.trans ?_ (ModuleCat.restrictScalars.smul_def (Scheme.ΓSpecIso R).inv.hom (M := M.carrier.val.obj (op z)) _ t).symm)
    suffices H : gammaSmul' M (a := z) ((Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom r)) t =
      gammaSmul' M (a := z) ((Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom s)) t by
      erw [gammaSmul'_def,gammaSmul'_def] at H
      exact H
    have inv (a : Γ(Spec R, ⊤)) : (Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom a) = a :=
      congrArg (fun f => f a) (Scheme.ΓSpecIso R).hom_inv_id
    erw [inv,inv]
    let u := e.inv.val.app (op z) t
    have hu : e.hom.val.app (op z) u = t :=
      congrArg (fun f => f.val.app (op z) t) e.inv_hom_id
    have H := (PresheafOfModules.naturality_apply e.hom.val ω.op u).trans
      ((hs _).trans (congrArg (gammaSmul' M (a := z) s) hu))
    erw [hr, carrierMap_gammaSmul' (D := L) (D' := M),hu] at H
    exact H
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1 eq

/-- Survivors at the same marking have isomorphic carriers and equal loop functions. -/
theorem bigJFixed_survivor_equal {Q B : StackInGroupoids.{0}} {n : ℕ}
    (x : St[Q] ⟶ St[B]) (v : x ≅ x) (b : St[B] ⟶ markedCurveStack n)
    (i : Fin n) (E₁ E₂ : StackFiniteLocallyFreeModule Q)
    (r s : ∀ R : CommRingCat.{0}, St[Q].obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
    (h₁ : BigJFixedSurvivor x v b i E₁ r) (h₂ : BigJFixedSurvivor x v b i E₂ s) :
    Nonempty (E₁.carrier ≅ E₂.carrier) ∧ ∀ R u, r R u = s R u := by
  obtain ⟨hG,hS,L,hL,⟨e⟩,hl⟩ := (BigJFixedSurvivor_iff ..).mp h₁
  obtain ⟨_,_,M,hM,⟨f⟩,hm⟩ := (BigJFixedSurvivor_iff ..).mp h₂
  obtain ⟨φ⟩ := isPrestableMarkedCotangentRepresentation_unique i hG hS hL hM
  refine ⟨⟨e ≪≫ stackFiniteLocallyFree_pullbackCarrierIso (W := Q)
    (Z := ⟨markedCurveStack n,hG,hS⟩) (x ≫ b) (A := L) (B := M) φ ≪≫ f.symm⟩, ?_⟩
  intro R u
  exact bigJFixed_survivor_scalar i hG hS L M hM φ R
    (((x ≫ b).app ⟨op (Spec R)⟩).toFunctor.obj u) _ _
    ((CoGrothendieck.map b).map ((CoGrothendieck.ι St[B] (Spec R)).map
      ((v.inv.as.app ⟨op (Spec R)⟩).toNatTrans.app u)))
    ((BigJFixedLoopScalar_iff ..).mp (hl R u)) ((BigJFixedLoopScalar_iff ..).mp (hm R u))
end HodgeAtoms.Stack
