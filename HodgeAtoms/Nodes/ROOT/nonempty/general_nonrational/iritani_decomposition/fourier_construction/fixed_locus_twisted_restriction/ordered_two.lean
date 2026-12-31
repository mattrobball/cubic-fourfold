module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_fold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projection_two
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

local notation "Base(" J ")" => StackOver.ofSlice (J).val (J).property.1 (J).property.2

/-- The actual ordered slice and all further pullbacks have the prescribed
two dual terms at each weight. The sum uses the genuine arm projections. -/
theorem bigJFixed_ordered_two {S : Scheme.{0}} {m : ℕ}
    (J : Fin (m+1) → FppfSliceStack S) (X : ∀ k : ℕ, (Fin k → Fin m) → StackOver S)
    (G : ∀ k : ℕ, (Fin k → Fin m) → FppfSliceStack S) :
    ∀
    (f : ∀ k e, Hom (Base(G k e)) (X k e)) (r : ∀ k e, Hom (X k e) (Base(G k e)))
    (c : ∀ k e, Hom (X k e) (Base(J (Fin.last m))))
    (w : ∀ k e (i : Fin k), Hom (X k e) (Base(J (e i).castSucc)))
    (p : ∀ k (e : Fin (k+1) → Fin m), Hom (X (k+1) e) (X k (fun j => e j.succ)))
    (q : ∀ k (e : Fin (k+1) → Fin m), Hom (X (k+1) e) (Base(J (e 0).castSucc)))
    (_step : ∀ k e, w (k+1) e 0 = q k e ∧
      (∀ i : Fin k, w (k+1) e i.succ = cmp(p k e,w k (fun j => e j.succ) i)) ∧
      c (k+1) e = cmp(p k e,c k (fun j => e j.succ)))
    (_cancel : ∀ k e, ∀ {Q A D : StackOver S} (t : Hom Q (X k e)) (v : Hom (X k e) A)
        (p : Hom Q A) (g : Hom A D),
        Nonempty Cell(t.left.vcomp v.left,p.left) →
        Nonempty Cell((t.left.vcomp (r k e).left).vcomp ((f k e).left.vcomp (v.left.vcomp g.left)),p.left.vcomp g.left))
    (hB : ∀ i, IsDeligneMumford (Base(J i)).X)
    (hH : IsDeligneMumford (Base(G m id)).X)
    {I : Type} (V₁ V₀ : ∀ i, I → Vec (Base(J i)).X) (W₁ W₀ : ∀ k e, I → Vec (Base(G k e)).X),
    let l := Fin.last m
    (∀ e, X 0 e = Base(J l) ∧ G 0 e = J l ∧ HEq (f 0 e) (𝟙 (Base(J l)).toOver) ∧
      HEq (c 0 e) (𝟙 (Base(J l)).toOver) ∧ HEq (W₁ 0 e) (V₁ l) ∧ HEq (W₀ 0 e) (V₀ l)) →
    let PL := fun k (e : Fin (k+1) → Fin m) =>
      (f (k+1) e).left.vcomp ((p k e).left.vcomp (r k (fun i => e i.succ)).left)
    let PR := fun k (e : Fin (k+1) → Fin m) =>
      (f (k+1) e).left.vcomp ((q k e).left.vcomp (𝟙 (Base(J (e 0).castSucc)).X.toSchPseudofunctor))
    (∀ k (e : Fin (k+1) → Fin m),
      let t := fun i : Fin k => e i.succ
      W₁ (k+1) e = (fun i => stackFiniteLocallyFree_biprod (PB(PL k e,W₁ k t i)) (PB(PR k e,V₁ (e 0).castSucc i))) ∧
      W₀ (k+1) e = (fun i => stackFiniteLocallyFree_biprod (PB(PL k e,W₀ k t i)) (PB(PR k e,V₀ (e 0).castSucc i)))) →
    let proj : ∀ i, Hom (X m id) (Base(J i)) :=
      Fin.lastCases (motive := fun i => Hom (X m id) (Base(J i))) (c m id) (w m id)
    let π : ∀ i, Arr (Base(G m id)).X (Base(J i)).X := fun i => (f m id).left.vcomp (proj i).left
    ∀ (χ : I) (A : ∀ i, DerivedCategory (DifferentialStackModules (Base(J i)).X)),
    (∀ i, ∃ K : CochainComplex (DifferentialStackModules (Base(J i)).X) ℤ,
      Two[K,V₁ i χ,V₀ i χ] ∧ Nonempty (DerivedCategory.Q.obj K ≅ A i)) →
    (∃ R : CochainComplex (DifferentialStackModules (Base(G m id)).X) ℤ,
      Two[R,W₁ m id χ,W₀ m id χ] ∧
      Nonempty (DerivedCategory.Q.obj R ≅ ⨁ fun i =>
        (dmStackDerivedPullback (π i) (hB i) hH).obj (A i))) ∧
    ∀ {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D) (j : Arr D (Base(G m id)).X)
      (γ : ∀ i, Arr D (Base(J i)).X),
    (∀ i, Nonempty Cell(j.vcomp (π i),γ i)) →
    ∃ R : CochainComplex (DifferentialStackModules D) ℤ,
      Two[R,PB(j,W₁ m id χ),PB(j,W₀ m id χ)] ∧
      Nonempty (DerivedCategory.Q.obj R ≅ ⨁ fun i =>
        (dmStackDerivedPullback (γ i) (hB i) hD).obj (A i)) := by
  intro f r c w p q step cancel hB hH I V₁ V₀ W₁ W₀ l seed PL PR add proj π χ A reps
  let B := fun i => Base(J i)
  let H := fun k e => Base(G k e)
  let F := (H m id).X
  choose K hK e using reps
  have term {U Z : FppfSliceStack S} {a : I → Vec (Base(U)).X} {b : I → Vec (Base(Z)).X}
      (h : U = Z) (h' : HEq a b) : HEq (a χ) (b χ) := by
    subst U
    cases eq_of_heq h'
    exact HEq.rfl
  have base (t) : X 0 t = B l ∧ H 0 t = B l ∧ HEq (f 0 t) (𝟙 (B l).toOver) ∧
      HEq (c 0 t) (𝟙 (B l).toOver) ∧ HEq (W₁ 0 t χ) (V₁ l χ) ∧ HEq (W₀ 0 t χ) (V₀ l χ) := by
    obtain ⟨hx,hg,hf,hc,hl,hr⟩ := seed t
    exact ⟨hx,congrArg (fun Z => Base(Z)) hg,hf,hc,term hg hl,term hg hr⟩
  have pull {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D) (j : Arr D F)
      (γ : ∀ i, Arr D (B i).X) (cells : ∀ i, Nonempty Cell(j.vcomp (π i),γ i)) :
      ∃ R : CochainComplex (DifferentialStackModules D) ℤ,
        Two[R,PB(j,W₁ m id χ),PB(j,W₀ m id χ)] ∧
        Nonempty (DerivedCategory.Q.obj R ≅ ⨁ fun i =>
          (dmStackDerivedPullback (γ i) (hB i) hD).obj (A i)) := by
    obtain ⟨R,hR,⟨iso⟩⟩ := bigJFixed_projection_two B X H f r c w p q step cancel hB
      (fun i => V₁ i χ) (fun i => V₀ i χ) (fun k e => W₁ k e χ) (fun k e => W₀ k e χ) K hK base
      (fun k t => ⟨congrFun (add k t).1 χ,congrFun (add k t).2 χ⟩) hD j γ cells
    exact ⟨R,hR,⟨iso ≪≫ biproduct.mapIso (fun i =>
      (dmStackDerivedPullback (γ i) (hB i) hD).mapIso (e i).some)⟩⟩
  refine ⟨?_,@pull⟩
  obtain ⟨R,hR,iso⟩ := pull hH (𝟙 F.toSchPseudofunctor) π
    (fun i => ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (π i)⟩)
  refine ⟨R,?_,iso⟩
  rw [stackFiniteLocallyFree_pullback_id_eq,stackFiniteLocallyFree_pullback_id_eq] at hR
  exact hR

end HodgeAtoms.Stack
