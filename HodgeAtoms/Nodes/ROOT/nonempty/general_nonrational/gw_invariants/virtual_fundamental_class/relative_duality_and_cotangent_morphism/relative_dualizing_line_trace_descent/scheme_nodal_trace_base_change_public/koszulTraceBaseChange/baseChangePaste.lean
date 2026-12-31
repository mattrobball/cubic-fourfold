module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.singleToPushforwardRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.pullbackSquareTransport.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange derivedPullbackSquareIso pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- Equal horizontal morphisms in a commutative square induce compatible derived pushforward
base-change maps. -/
theorem derivedPushforwardBaseChange_congr {S C S' C' : Scheme.{u}}
    {f : C ⟶ S} {f' : C' ⟶ S'} {g₁ g₂ : S' ⟶ S} {g'₁ g'₂ : C' ⟶ C}
    (hg : g₁ = g₂) (hg' : g'₁ = g'₂) (w₁ : g'₁ ≫ f = f' ≫ g₁) (w₂ : g'₂ ≫ f = f' ≫ g₂)
    (ω : DerivedCategory C.Modules) :
    (eqToIso (congrArg (fun j : S' ⟶ S => L[j]) hg)).hom.app (R[f].obj ω) ≫
        (derivedPushforwardBaseChange f f' g₂ g'₂ ⟨w₂⟩).app ω =
      (derivedPushforwardBaseChange f f' g₁ g'₁ ⟨w₁⟩).app ω ≫
        R[f'].map ((eqToIso (congrArg (fun j : C' ⟶ C => L[j]) hg')).hom.app ω) := by
  have hα :
      Functor.whiskerRight (eqToIso (congrArg (fun j : S' ⟶ S => L[j]) hg)).hom L[f'] ≫
          (derivedPullbackSquareIso f f' g₂ g'₂ ⟨w₂⟩).hom =
        (derivedPullbackSquareIso f f' g₁ g'₁ ⟨w₁⟩).hom ≫
          Functor.whiskerLeft L[f] (eqToIso (congrArg (fun j : C' ⟶ C => L[j]) hg')).hom := by
    subst hg hg'
    simp
  have hGen : ∀ (L₁ : DerivedCategory S.Modules ⥤ DerivedCategory C.Modules)
      (R₁ : DerivedCategory C.Modules ⥤ DerivedCategory S.Modules)
      (L₂ : DerivedCategory S'.Modules ⥤ DerivedCategory C'.Modules)
      (R₂ : DerivedCategory C'.Modules ⥤ DerivedCategory S'.Modules)
      (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
      (G₁ G₂ : DerivedCategory S.Modules ⥤ DerivedCategory S'.Modules)
      (H₁ H₂ : DerivedCategory C.Modules ⥤ DerivedCategory C'.Modules)
      (u : G₁ ⟶ G₂) (v : H₁ ⟶ H₂)
      (α₁ : G₁ ⋙ L₂ ⟶ L₁ ⋙ H₁) (α₂ : G₂ ⋙ L₂ ⟶ L₁ ⋙ H₂)
      (b₁ : R₁ ⋙ G₁ ⟶ H₁ ⋙ R₂) (b₂ : R₁ ⋙ G₂ ⟶ H₂ ⋙ R₂),
      b₁ = mateEquiv adj₁ adj₂ α₁ →
      b₂ = mateEquiv adj₁ adj₂ α₂ →
      Functor.whiskerRight u L₂ ≫ α₂ = α₁ ≫ Functor.whiskerLeft L₁ v →
      u.app (R₁.obj ω) ≫ b₂.app ω = b₁.app ω ≫ R₂.map (v.app ω) := by
    intro L₁ R₁ L₂ R₂ adj₁ adj₂ G₁ G₂ H₁ H₂ u v α₁ α₂ b₁ b₂ hb₁ hb₂ hα'
    subst hb₁ hb₂
    apply (adj₂.homEquiv _ _).symm.injective
    rw [adj₂.homEquiv_counit, adj₂.homEquiv_counit]
    simp only [Functor.map_comp, Category.assoc]
    have hc : L₂.map (R₂.map (v.app ω)) ≫ adj₂.counit.app (H₂.obj ω) =
        adj₂.counit.app (H₁.obj ω) ≫ v.app ω := adj₂.counit.naturality (v.app ω)
    have hm1 := mateEquiv_counit adj₁ adj₂ α₁ ω
    have hm2 := mateEquiv_counit adj₁ adj₂ α₂ ω
    rw [hc, reassoc_of% hm1, hm2]
    have h := NatTrans.congr_app hα' (R₁.obj ω)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
    have hv : H₁.map (adj₁.counit.app ω) ≫ v.app ω =
        v.app (L₁.obj (R₁.obj ω)) ≫ H₂.map (adj₁.counit.app ω) :=
      v.naturality (adj₁.counit.app ω)
    rw [← Category.assoc, h, Category.assoc, hv]
  exact hGen L[f] R[f] L[f'] R[f']
    (Scheme.Modules.derivedAdjunction f) (Scheme.Modules.derivedAdjunction f')
    L[g₁] L[g₂] L[g'₁] L[g'₂]
    (eqToIso (congrArg (fun j : S' ⟶ S => L[j]) hg)).hom
    (eqToIso (congrArg (fun j : C' ⟶ C => L[j]) hg')).hom
    (derivedPullbackSquareIso f f' g₁ g'₁ ⟨w₁⟩).hom
    (derivedPullbackSquareIso f f' g₂ g'₂ ⟨w₂⟩).hom
    (derivedPushforwardBaseChange f f' g₁ g'₁ ⟨w₁⟩)
    (derivedPushforwardBaseChange f f' g₂ g'₂ ⟨w₂⟩)
    (Scheme.Modules.derivedPushforwardBaseChange_eq_mate f f' g₁ g'₁ ⟨w₁⟩)
    (Scheme.Modules.derivedPushforwardBaseChange_eq_mate f f' g₂ g'₂ ⟨w₂⟩)
    hα

/-- Abstract categorical chase for pasting two ways around a commutative cube of functors. -/
theorem cube_paste_chase {𝒟 𝒞 : Type*} [Category* 𝒟] [Category* 𝒞] (R : 𝒞 ⥤ 𝒟)
    {A₀ A₁ A₂ A₃ : 𝒟} {X₁ X₂ Z : 𝒞}
    {s : A₀ ⟶ A₁} {mL : A₁ ⟶ R.obj Z} {mR : A₀ ⟶ R.obj Z}
    {c₁ : A₁ ⟶ A₂} {c₂ : A₀ ⟶ A₃} {e₁ : A₃ ⟶ A₂}
    {b₁ : A₂ ⟶ R.obj X₁} {b₂ : A₃ ⟶ R.obj X₂} {e₂ : X₂ ⟶ X₁}
    {p₁ : X₁ ⟶ Z} {p₂ : X₂ ⟶ Z}
    (hmL : mL = c₁ ≫ b₁ ≫ R.map p₁)
    (hmR : mR = c₂ ≫ b₂ ≫ R.map p₂)
    (hsc : s ≫ c₁ = c₂ ≫ e₁)
    (hcongr : e₁ ≫ b₁ = b₂ ≫ R.map e₂)
    (hp : e₂ ≫ p₁ = p₂) :
    s ≫ mL = mR := by
  rw [hmL, hmR, ← Category.assoc, hsc, Category.assoc, ← Category.assoc e₁, hcongr,
    Category.assoc, ← R.map_comp, hp]

/-- Pasting the derived pushforward base-change maps with morphisms on the pulled-back objects
around a general commutative cube of schemes. -/
theorem derivedDirectImage_cube_paste
    {C P C' P' X X' Y Y' : Scheme.{u}}
    (i : C ⟶ P) (i' : C' ⟶ P') (h : P' ⟶ P) (g' : C' ⟶ C)
    (a : X ⟶ P) (a' : X' ⟶ P') (j : X' ⟶ X)
    (q : Y ⟶ X) (q' : Y' ⟶ X') (ψ : Y' ⟶ Y) (k : Y ⟶ C) (k' : Y' ⟶ C')
    (wi : g' ≫ i = i' ≫ h) (wa : a' ≫ h = j ≫ a) (wq : k ≫ i = q ≫ a)
    (wq' : k' ≫ i' = q' ≫ a') (w0 : ψ ≫ q = q' ≫ j) (ek : k' ≫ g' = ψ ≫ k)
    {ω : DerivedCategory C.Modules} {ω' : DerivedCategory C'.Modules}
    {M : DerivedCategory Y.Modules} {M' : DerivedCategory Y'.Modules}
    (d_lam : L[g'].obj ω ⟶ ω') (d_ℓ : L[k].obj ω ⟶ M)
    (d_u : L[ψ].obj M ⟶ M') (d_ℓ' : L[k'].obj ω' ⟶ M')
    (d₁ : L[ψ ≫ k].obj ω ⟶ M') (d₂ : L[k' ≫ g'].obj ω ⟶ M')
    (hd1 : L[ψ].map d_ℓ ≫ d_u = (Scheme.Modules.derivedPullbackComp ψ k).hom.app ω ≫ d₁)
    (hd2 : L[k'].map d_lam ≫ d_ℓ' = (Scheme.Modules.derivedPullbackComp k' g').hom.app ω ≫ d₂)
    (hd3 : (eqToIso (congrArg (fun j' : Y' ⟶ C => L[j']) ek)).hom.app ω ≫ d₁ = d₂) :
    (derivedPullbackSquareIso a a' h j ⟨wa.symm⟩).hom.app (R[i].obj ω) ≫
        L[j].map ((derivedPushforwardBaseChange i q a k ⟨wq⟩).app ω ≫ R[q].map d_ℓ) ≫
        (derivedPushforwardBaseChange q q' j ψ ⟨w0⟩).app M ≫ R[q'].map d_u =
      L[a'].map ((derivedPushforwardBaseChange i i' h g' ⟨wi⟩).app ω ≫ R[i'].map d_lam) ≫
        (derivedPushforwardBaseChange i' q' a' k' ⟨wq'⟩).app ω' ≫ R[q'].map d_ℓ' := by
  have w1 : (ψ ≫ k) ≫ i = q' ≫ j ≫ a := by
    rw [Category.assoc, wq, ← Category.assoc, w0, Category.assoc]
  have w2 : (k' ≫ g') ≫ i = q' ≫ a' ≫ h := by
    rw [Category.assoc, wi, ← Category.assoc, wq', Category.assoc]
  have hLeft := derivedBaseChangeMap_comp wq w0 w1 d_ℓ d_u d₁ hd1
  have hRight := derivedBaseChangeMap_comp wi wq' w2 d_lam d_ℓ' d₂ hd2
  have h1 : (derivedPullbackSquareIso a a' h j ⟨wa.symm⟩).hom.app (R[i].obj ω) ≫
      (Scheme.Modules.derivedPullbackComp j a).hom.app (R[i].obj ω) =
      (Scheme.Modules.derivedPullbackComp a' h).hom.app (R[i].obj ω) ≫
        (eqToIso (congrArg (fun j' : X' ⟶ P => L[j']) wa)).hom.app (R[i].obj ω) :=
    comp_symm_app (by
      rw [Scheme.Modules.derivedPullbackSquareIso_eq_comp]) (R[i].obj ω)
  have h2 := derivedPushforwardBaseChange_congr wa ek w2 w1 ω
  exact cube_paste_chase R[q'] hLeft hRight h1 h2 hd3

/-- Pasting the derived pushforward base-change maps with one-term pullback framings around a
general commutative cube of schemes. -/
theorem derivedDirectImage_cube_paste_single
    {C P C' P' X X' Y Y' : Scheme.{u}}
    (i : C ⟶ P) (i' : C' ⟶ P') (h : P' ⟶ P) (g' : C' ⟶ C)
    (a : X ⟶ P) (a' : X' ⟶ P') (j : X' ⟶ X)
    (q : Y ⟶ X) (q' : Y' ⟶ X') (ψ : Y' ⟶ Y) (k : Y ⟶ C) (k' : Y' ⟶ C')
    (wi : g' ≫ i = i' ≫ h) (wa : a' ≫ h = j ≫ a) (wq : k ≫ i = q ≫ a)
    (wq' : k' ≫ i' = q' ≫ a') (w0 : ψ ≫ q = q' ≫ j) (ek : k' ≫ g' = ψ ≫ k)
    (n : ℤ) {L : C.Modules} {L' : C'.Modules} {M : Y.Modules} {M' : Y'.Modules}
    (lam : (pullback g').obj L ≅ L') (ℓ : (pullback k).obj L ≅ M)
    (u : (pullback ψ).obj M ≅ M') (ℓ' : (pullback k').obj L' ≅ M')
    (hFrame : ((Scheme.Modules.pullbackComp k' g').app L).symm ≪≫
        (pullback k').mapIso lam ≪≫ ℓ' =
      (Scheme.Modules.pullbackCongr ek).app L ≪≫
        ((Scheme.Modules.pullbackComp ψ k).app L).symm ≪≫ (pullback ψ).mapIso ℓ ≪≫ u) :
    (derivedPullbackSquareIso a a' h j ⟨wa.symm⟩).hom.app (R[i].obj ((D[C, n]).obj L)) ≫
        L[j].map ((derivedPushforwardBaseChange i q a k ⟨wq⟩).app ((D[C, n]).obj L) ≫
          R[q].map (isSchemeAffinePullSingle k n ℓ)) ≫
        (derivedPushforwardBaseChange q q' j ψ ⟨w0⟩).app ((D[Y, n]).obj M) ≫
          R[q'].map (isSchemeAffinePullSingle ψ n u) =
      L[a'].map ((derivedPushforwardBaseChange i i' h g' ⟨wi⟩).app ((D[C, n]).obj L) ≫
          R[i'].map (isSchemeAffinePullSingle g' n lam)) ≫
        (derivedPushforwardBaseChange i' q' a' k' ⟨wq'⟩).app ((D[C', n]).obj L') ≫
          R[q'].map (isSchemeAffinePullSingle k' n ℓ') := by
  have hd1 := isSchemeAffinePullSingle_comp ψ k n ℓ u
  have hd2 : L[k'].map (isSchemeAffinePullSingle g' n lam) ≫ isSchemeAffinePullSingle k' n ℓ' =
      (Scheme.Modules.derivedPullbackComp k' g').hom.app ((D[C, n]).obj L) ≫
        isSchemeAffinePullSingle (k' ≫ g') n
          ((Scheme.Modules.pullbackCongr ek).app L ≪≫
            ((Scheme.Modules.pullbackComp ψ k).app L).symm ≪≫ (pullback ψ).mapIso ℓ ≪≫ u) := by
    refine (isSchemeAffinePullSingle_comp k' g' n lam ℓ').trans ?_
    exact congrArg (_ ≫ ·) (congrArg (isSchemeAffinePullSingle (k' ≫ g') n) hFrame)
  have hd3 := isSchemeAffinePullSingle_congr ek n
    (((Scheme.Modules.pullbackComp ψ k).app L).symm ≪≫ (pullback ψ).mapIso ℓ ≪≫ u)
  exact derivedDirectImage_cube_paste i i' h g' a a' j q q' ψ k k'
    wi wa wq wq' w0 ek
    (isSchemeAffinePullSingle g' n lam) (isSchemeAffinePullSingle k n ℓ)
    (isSchemeAffinePullSingle ψ n u) (isSchemeAffinePullSingle k' n ℓ')
    (isSchemeAffinePullSingle (ψ ≫ k) n
      (((Scheme.Modules.pullbackComp ψ k).app L).symm ≪≫ (pullback ψ).mapIso ℓ ≪≫ u))
    (isSchemeAffinePullSingle (k' ≫ g') n
      ((Scheme.Modules.pullbackCongr ek).app L ≪≫
        ((Scheme.Modules.pullbackComp ψ k).app L).symm ≪≫ (pullback ψ).mapIso ℓ ≪≫ u))
    hd1 hd2 hd3

/-- Transporting the affine Koszul trace equation along a base-change square of functors. -/
theorem trace_chase_baseChange
    {X X' P P' : Type*} [Category* X] [Category* X'] [Category* P] [Category* P']
    {La : P ⥤ X} {Lj : X ⥤ X'} {Lh : P ⥤ P'} {La' : P' ⥤ X'}
    (c : Lh ⋙ La' ≅ La ⋙ Lj)
    {S N V : X} {S' N' V' : X'} {Q T : P} {Q' T' : P'}
    {n : S ⟶ N} {m : La.obj Q ⟶ N} (hm₀ : IsIso m) {τ : Q ⟶ T} {p : La.obj T ⟶ V} {w : S ⟶ V}
    {n' : S' ⟶ N'} {m' : La'.obj Q' ⟶ N'} {τ' : Q' ⟶ T'} {p' : La'.obj T' ⟶ V'} {w' : S' ⟶ V'}
    {b : Lh.obj Q ⟶ Q'} (hb : IsIso b) {u : Lh.obj T ⟶ T'}
    (hτ : b ≫ τ' = Lh.map τ ≫ u)
    {s : Lj.obj S ⟶ S'} {θ : Lj.obj N ⟶ N'} {v : Lj.obj V ⟶ V'}
    (hs : IsIso s) (hθ : IsIso θ)
    (h : n ≫ inv m ≫ La.map τ ≫ p = w)
    (h1 : c.hom.app Q ≫ Lj.map m ≫ θ = La'.map b ≫ m')
    (h2 : c.hom.app T ≫ Lj.map p ≫ v = La'.map u ≫ p')
    (h3 : Lj.map n ≫ θ = s ≫ n')
    (h4 : Lj.map w ≫ v = s ≫ w') :
    ∃ _ : IsIso m', n' ≫ inv m' ≫ La'.map τ' ≫ p' = w' := by
  have hLb : IsIso (La'.map b) := Functor.map_isIso La' b
  have e : m' = inv (La'.map b) ≫ c.hom.app Q ≫ Lj.map m ≫ θ := by
    rw [h1, IsIso.inv_hom_id_assoc]
  have hm : IsIso m' := by rw [e]; exact IsIso.comp_isIso
  refine ⟨hm, ?_⟩
  have h5 : θ ≫ inv m' = Lj.map (inv m) ≫ c.inv.app Q ≫ La'.map b := by
    rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, ← h1, Iso.inv_hom_id_app_assoc,
      ← Category.assoc, ← Lj.map_comp, IsIso.inv_hom_id, Lj.map_id, Category.id_comp]
  have h6 : c.inv.app Q ≫ La'.map (Lh.map τ) = Lj.map (La.map τ) ≫ c.inv.app T :=
    (c.inv.naturality τ).symm
  have h7 : c.inv.app T ≫ La'.map u ≫ p' = Lj.map p ≫ v := by
    rw [← h2, Iso.inv_hom_id_app_assoc]
  rw [← cancel_epi s, ← h4, ← h, ← reassoc_of% h3, reassoc_of% h5,
    ← Functor.map_comp_assoc La' b τ', hτ, Functor.map_comp_assoc La', reassoc_of% h6, h7]
  simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms
