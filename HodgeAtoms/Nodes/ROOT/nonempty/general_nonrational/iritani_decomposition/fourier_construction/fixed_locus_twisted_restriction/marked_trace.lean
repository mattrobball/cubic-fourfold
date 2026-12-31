module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_squares

public section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
set_option cleanup.letToHave false
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr[" G "," M "]" => groupSchemeActionProjectionPseudofunctor G M

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- A marked cartesian lift simultaneously gives both paste identities, the
comparison over the prestable curve and the translation identity for the trace. -/
theorem bigJFixed_marked_trace
    {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{0}}
    {g p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {ψ : Cell[M.X,B;g,p]} {a : DmStackGroupAction (G := G) M.X M.toBase}
    {hi : a.smul.vcomp p = (pr[G,M]).vcomp p}
    (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) g p q ψ a hi) :
    let X := twoFibreProductStack g q
    let π : StackInGroupoids.Hom X M.X := TauCeti.Stack.twoFiberProduct.fst g q
    let ρ : StackInGroupoids.Hom X C := TauCeti.Stack.twoFiberProduct.snd g q
    let U : StackOver S := ⟨X, (TauCeti.Stack.twoFiberProduct.fst g q).vcomp M.toBase⟩
    let Y := (groupSchemeActionProduct G U).X
    let T := (groupSchemeActionProduct G (⟨M.X,M.toBase⟩ : StackOver S)).X
    let a₁ : T.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := a.smul
    let b₁ : T.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := pr[G,M]
    let m : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor := K.projection.onProduct
    let k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor := K.action.smul
    let l : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor := pr[G,U]
    let c : Cell[T,B;b₁.vcomp g,a₁.vcomp g] :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b₁ ψ ≪≫
        eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a₁ ψ.symm
    let d : Cell[Y,C;k.vcomp ρ,l.vcomp ρ] := eqToIso K.smul_rho
    ∀ (sq : DmActionCartesianSquares (C := U) (M := M) K.projection)
      (hU : IsDeligneMumford X) (hM : IsDeligneMumford M.X)
      (hGU : IsDeligneMumford Y) (hGM : IsDeligneMumford T)
      (hZ : IsDeligneMumford (tripDom (G := G) U.toBase))
      (hW : IsDeligneMumford (tripDom (G := G) M.toBase))
      {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
      (hc : hasAffineNodalSchemeCharts π)
      (A : Der[X])
      (dA : EquivariantActionGroupoidDescent S G hU K.action A
        hGU (smallEtaleHasDerivedCategory _) hZ (smallEtaleHasDerivedCategory _))
      {V : Der[M.X]}
      (eV : V ≅ (unboundedTotalDirectImage E[π,hM,hU]).obj
        (A ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules X) (-1)).obj
          (system.descent π hU hM hc).data.line))
      (dV : EquivariantActionGroupoidDescent S G hM a V
        hGM (smallEtaleHasDerivedCategory _) hW (smallEtaleHasDerivedCategory _))
      (_resolved : IsResolvedCotangentImage (U := X) (M := M.X) (π := π) (actU := K.action) (actM := a)
        K.projection hU hM hGU hGM sq hZ hW system hc A dA eV dV)
      {Z W : StackInGroupoids.{0}}
      (hZ₀ : IsDeligneMumford Z) (hW₀ : IsDeligneMumford W)
      (j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
      (r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      (_hr : hasAffineNodalSchemeCharts r)
      (θ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (τ : W.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      (outer : Square[Z.toSchPseudofunctor; θ, r; π, τ])
      (ep : Cell[W,M.X;j.vcomp b₁,τ]) (ea : Cell[W,M.X;j.vcomp a₁,τ]),
      (Pseudofunctor.StrongTrans.associator j b₁ g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ep g).hom =
        j ◁ c.hom ≫ (Pseudofunctor.StrongTrans.associator j a₁ g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ea g).hom →
      ∃ (i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
        (sq₂ : Square[Z.toSchPseudofunctor; i, r; m, j])
        (e : Cell[Z,X;i.vcomp l,θ])
        (t : Cell[Z,X;i.vcomp k,i.vcomp l]),
        IsNodalSquarePaste (X := X) (Y := Y) (T := T) (k := l) (g := b₁) (q := m) (f := π) sq.projection sq₂ outer e ep ∧
        IsNodalSquarePaste (X := X) (Y := Y) (T := T) (k := k) (g := a₁) (q := m) (f := π) sq.action sq₂ outer (t ≪≫ e) ea ∧
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) t ρ).hom = (Pseudofunctor.StrongTrans.associator i k ρ).hom ≫ i ◁ d.hom ≫
          (Pseudofunctor.StrongTrans.associator i l ρ).inv ∧
        IsTraceTranslation (k := l) (g := b₁) (k₂ := k) (g₂ := a₁)
          (i := i) (j := j) outer e ep (t ≪≫ e) ea hU hM hGU hGM hZ₀ hW₀
          (A := A) (H := (DerivedCategory.singleFunctor (DifferentialStackModules X) (-1)).obj
            (system.descent π hU hM hc).data.line) eV dA.descentIso.hom dV.descentIso.hom := by
  dsimp only
  intro sq hU hM hGU hGM hZ hW tr system hc A dA V eV dV resolved
    Z W hZ₀ hW₀ j r hr θ τ outer ep ea H
  obtain ⟨i,sq₂,e,t,hp,ha,ht⟩ := bigJFixed_marked_squares (M := M) (B := B) (C := C) (g := g) (p := p) (q := q) (ψ := ψ) (a := a) (hi := hi) K sq (Z := Z) (W := W) j r θ τ outer ep ea H
  refine ⟨i,sq₂,e,t,hp,ha,ht,?_⟩
  exact bigJFixed_invariant_trace K.projection hU hM hGU hGM sq hZ hW system hc A dA eV dV
    resolved (Z := Z) (W := W) hZ₀ hW₀ (i := i) (j := j) (r := r) hr (kOuter := θ) (gOuter := τ) sq₂ outer e ep hp (t ≪≫ e) ea ha

end HodgeAtoms
