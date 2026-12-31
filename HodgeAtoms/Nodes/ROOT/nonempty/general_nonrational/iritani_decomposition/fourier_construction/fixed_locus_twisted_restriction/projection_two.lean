module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_fold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projection_fold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pulled_sum_two
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "Arr" => StackInGroupoids.Hom
local notation "Cell(" f "," g ")" => @Iso _ Pseudofunctor.StrongTrans.homCategory f g
local notation "PB(" f "," B ")" => stackFiniteLocallyFree_pullback f B
local notation "Et(" F ")" => stackFiniteLocallyFree_toEtale F
local notation "Vec" => StackFiniteLocallyFreeModule
local notation "Hom" => StackOver.Hom
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack _)) inferInstance _ _ _ f g

open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))

local notation "Tot[" B "]" => (List.ofFn B).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

/-- A weight on the arm product admits a two-term representative with the
recursive dual bundles, even after pulling to a further slice and replacing
the projections by isomorphic maps. -/
theorem bigJFixed_projection_two {S : Scheme.{0}} {m : ℕ}
    (B : Fin (m+1) → StackOver S) (X H : ∀ k : ℕ, (Fin k → Fin m) → StackOver S)
    (f : ∀ k e, Hom (H k e) (X k e)) (r : ∀ k e, Hom (X k e) (H k e))
    (c : ∀ k e, Hom (X k e) (B (Fin.last m)))
    (w : ∀ k e (i : Fin k), Hom (X k e) (B (e i).castSucc))
    (p : ∀ k (e : Fin (k+1) → Fin m), Hom (X (k+1) e) (X k (fun j => e j.succ)))
    (q : ∀ k (e : Fin (k+1) → Fin m), Hom (X (k+1) e) (B (e 0).castSucc))
    (step : ∀ k e, w (k+1) e 0 = q k e ∧
      (∀ i : Fin k, w (k+1) e i.succ = cmp(p k e,w k (fun j => e j.succ) i)) ∧
      c (k+1) e = cmp(p k e,c k (fun j => e j.succ)))
    (cancel : ∀ k e, ∀ {Q A D : StackOver S} (t : Hom Q (X k e)) (v : Hom (X k e) A)
        (p : Hom Q A) (g : Hom A D),
        Nonempty Cell(t.left.vcomp v.left,p.left) →
        Nonempty Cell((t.left.vcomp (r k e).left).vcomp ((f k e).left.vcomp (v.left.vcomp g.left)),p.left.vcomp g.left))
    (hB : ∀ i, IsDeligneMumford (B i).X)
    (V₁ V₀ : ∀ i, Vec (B i).X) (W₁ W₀ : ∀ k e, Vec (H k e).X)
    (K : ∀ i, CochainComplex (DifferentialStackModules (B i).X) ℤ)
    (hK : ∀ i, Two[K i,V₁ i,V₀ i]) :
    let l := Fin.last m
    (∀ e, X 0 e = B l ∧ H 0 e = B l ∧ HEq (f 0 e) (𝟙 (B l).toOver) ∧
      HEq (c 0 e) (𝟙 (B l).toOver) ∧ HEq (W₁ 0 e) (V₁ l) ∧ HEq (W₀ 0 e) (V₀ l)) →
    let PL := fun k (e : Fin (k+1) → Fin m) =>
      (f (k+1) e).left.vcomp ((p k e).left.vcomp (r k (fun i => e i.succ)).left)
    let PR := fun k (e : Fin (k+1) → Fin m) =>
      (f (k+1) e).left.vcomp ((q k e).left.vcomp (𝟙 (B (e 0).castSucc).X.toSchPseudofunctor))
    (∀ k (e : Fin (k+1) → Fin m),
      let t := fun i : Fin k => e i.succ
      W₁ (k+1) e = stackFiniteLocallyFree_biprod (PB(PL k e,W₁ k t)) (PB(PR k e,V₁ (e 0).castSucc)) ∧
      W₀ (k+1) e = stackFiniteLocallyFree_biprod (PB(PL k e,W₀ k t)) (PB(PR k e,V₀ (e 0).castSucc))) →
    let proj : ∀ i, Hom (X m id) (B i) :=
      Fin.lastCases (motive := fun i => Hom (X m id) (B i)) (c m id) (w m id)
    ∀ {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D) (j : Arr D (H m id).X)
      (γ : ∀ i, Arr D (B i).X),
    (∀ i, Nonempty Cell(j.vcomp ((f m id).left.vcomp (proj i).left),γ i)) →
    ∃ R : CochainComplex (DifferentialStackModules D) ℤ,
      Two[R,PB(j,W₁ m id),PB(j,W₀ m id)] ∧
      Nonempty (DerivedCategory.Q.obj R ≅ ⨁ fun i =>
        (dmStackDerivedPullback (γ i) (hB i) hD).obj (DerivedCategory.Q.obj (K i))) := by
  intro l seed PL PR add proj D hD j γ cells
  let π := fun i => j.vcomp ((f m id).left.vcomp (proj i).left)
  have compare (i) (V : Vec (B i).X) : Nonempty (EtaleOf (PB(π i,V)) ≅ EtaleOf (PB(γ i,V))) := by
    let u : Arr (B i).X (B i).X := 𝟙 (B i).X.toSchPseudofunctor
    obtain ⟨e⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso (π i) u (γ i)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (π i) ≪≫ (cells i).some) V
    have h : PB(u,V) = V := stackFiniteLocallyFree_pullback_id_eq V
    let b := eqToIso (congrArg (fun X => (stackFiniteLocallyFree_pullback (π i) X).carrier) h.symm)
    exact ⟨(SheafOfModules.restrictScalars (structureSheafComparison D).hom).mapIso
      (stackFiniteLocallyFree_toEtaleIso_of_carrierIso (b ≪≫ e))⟩
  choose M hM iso using fun i => bigJFixed_pull_two (γ i) (hB i) hD (hK i)
  let A₁ := fun i => PB(π i,V₁ i)
  let A₀ := fun i => PB(π i,V₀ i)
  have aux (i) : Two[M i,A₁ i,A₀ i] := by
    obtain ⟨hl,hr,fl,fr,⟨e₁⟩,⟨e₀⟩⟩ := hM i
    exact ⟨hl,hr,fl,fr,⟨(compare i (V₁ i)).some ≪≫ e₁⟩,⟨(compare i (V₀ i)).some ≪≫ e₀⟩⟩
  obtain ⟨R,⟨hl,hr,fl,fr,⟨e₁⟩,⟨e₀⟩⟩,⟨e⟩⟩ := bigJFixed_sum_two M A₁ A₀ aux
  obtain ⟨left⟩ := bigJFixed_projection_fold B X H f r c w p q step cancel V₁ W₁
    (fun i => by obtain ⟨a,b,d,g,z,_⟩ := seed i; exact ⟨a,b,d,g,z⟩) (fun k i => (add k i).1) j
  obtain ⟨right⟩ := bigJFixed_projection_fold B X H f r c w p q step cancel V₀ W₀
    (fun i => by obtain ⟨a,b,d,g,_,z⟩ := seed i; exact ⟨a,b,d,g,z⟩) (fun k i => (add k i).2) j
  let T := SheafOfModules.restrictScalars (structureSheafComparison D).hom
  exact ⟨R,⟨hl,hr,fl,fr,⟨T.mapIso left ≪≫ e₁⟩,⟨T.mapIso right ≪≫ e₀⟩⟩,
    ⟨e ≪≫ biproduct.mapIso (fun i => (iso i).some)⟩⟩

end HodgeAtoms.Stack
