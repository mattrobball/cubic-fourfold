module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coordinate_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_triangle
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option quotPrecheck false
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- **The ambient equation on a power from its coordinates.** Let `i : F ⟶ Y` be a map of
schemes over the base with `Y` smooth, `J` a map of the `n`-th powers compatible with the
projections, `u` a map from a test stack to the power of `F`, and let `ρ`, `σ` be the
coordinate maps and the coordinate decomposition of the pulled back dual cotangent object
of the power of `Y`, as produced by the node retract of a power. If a map `z` into the
pulled back dual cotangent object has, in these coordinates, components `w k` transported
by the composition isomorphisms, and every `w k` satisfies the cotangent descent equation
of `Y` along the `k`-th coordinate of `u ≫ J`, then `z` satisfies the cotangent descent
equation of the power of `Y` along `u ≫ J`. -/
theorem bigJFixed_power_amb (Y F : Over SC) [Smooth Y.hom] (i : F ⟶ Y)
    (PY : RelativeDmCotangentPresentation (sm Y.hom))
    {BY : D[schemeStack Y.left]} (hBY : IsBundleComplex BY) (φY : BY ≅ (PY.cotangentObject (dm Y.left) bas))
    (e : (dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY) ≅ complexDual ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (PY.cotangentObject (dm Y.left) bas)))
    (he : e.hom = dualPullback (dm Y.left) (dm F.left) (sm i.left) BY ≫
      complexDualMap ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).map φY.inv))
    (n : ℕ) (J : schemePower F n ⟶ schemePower Y n)
    (hk : ∀ k : Fin n, (sm pr(F,n,k) ≫ sm i.left : rep (schemePower F n).left ⟶ rep Y.left) =
      sm J.left ≫ sm pr(Y,n,k))
    (LY : RelativeDmCotangentPresentation (sm (schemePower Y n).hom))
    {K : D[schemeStack (schemePower Y n).left]}
    (φX : K ≅ LY.cotangentObject (dm (schemePower Y n).left) bas)
    {Bs : StackInGroupoids.{0}} (hB : IsDeligneMumford Bs)
    (u : St Bs ⟶ rep (schemePower F n).left)
    (ρ : ∀ k : Fin n, complexDual ((dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).obj K) ⟶ (dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).obj ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY)))
    (hρ : ∀ k : Fin n, ρ k ≫ (dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).map e.hom ≫
        dualPullback (dm F.left) (dm (schemePower F n).left) (sm pr(F,n,k)) ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (PY.cotangentObject (dm Y.left) bas)) =
      complexDualMap (((((dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left) (dm (schemePower F n).left)).app (PY.cotangentObject (dm Y.left) bas)).symm ≪≫ eqToIso (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left => (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj (PY.cotangentObject (dm Y.left) bas)) (hk k)) ≪≫ (dmDerivedPullbackCompIso (sm pr(Y,n,k)) (sm J.left) (dm Y.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).app (PY.cotangentObject (dm Y.left) bas)).hom ≫
        (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).map (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y n).left) bas bas (sm Y.hom) (sm (schemePower Y n).hom) (sm pr(Y,n,k)) (𝟙 _) ((bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom (WidePullback.π_arrow _ _)).some) PY LY).val) ≫ (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).map φX.inv))
    (σ : (dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).obj (complexDual K) ≅ ⨁ fun k => (dmStackDerivedPullback u (dm (schemePower F n).left) hB).obj ((dmStackDerivedPullback (sm pr(F,n,k)) (dm F.left) (dm (schemePower F n).left)).obj ((dmStackDerivedPullback (sm i.left) (dm Y.left) (dm F.left)).obj (complexDual BY))))
    (hσ : ∀ k, σ.hom ≫ biproduct.π _ k =
      (dmDerivedPullbackCompIso (sm J.left) u (dm (schemePower Y n).left) (dm (schemePower F n).left) hB).hom.app (complexDual K) ≫ (dmStackDerivedPullback u (dm (schemePower F n).left) hB).map (dualPullback (dm (schemePower Y n).left) (dm (schemePower F n).left) (sm J.left) K ≫ ρ k))
    {D : StackInGroupoids.{0}} (hD : IsAlgebraicStack D) (kq : St Bs ⟶ St D)
    (N : RelativeDmCotangentPresentation kq) (b : St D ⟶ rep SC)
    (ec : (u ≫ sm J.left) ≫ sm (schemePower Y n).hom ≅ kq ≫ b)
    (ei : ∀ k : Fin n, ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) ≫ sm Y.hom ≅ kq ≫ b)
    {X : D[Bs]} (ψ : complexDual X ⟶ N.cotangentObject hB hD)
    (w : ∀ k : Fin n, X ⟶ (dmStackDerivedPullback ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) (dm Y.left) hB).obj (complexDual BY))
    (hw : ∀ k : Fin n, pullbackToDual hB (dm Y.left) ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) BY ≫ complexDualMap (w k) ≫ ψ =
      (dmStackDerivedPullback ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) (dm Y.left) hB).map φY.hom ≫
        (RelativeDmCotangentDescent (dm Y.left) hB bas hD (sm Y.hom) kq ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) b (ei k) PY N).val)
    (z : X ⟶ (dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).obj (complexDual K))
    (hz : ∀ k : Fin n, z ≫ σ.hom ≫ biproduct.π _ k = w k ≫
      ((dmDerivedPullbackCompIso (sm pr(Y,n,k)) (u ≫ sm J.left) (dm Y.left) (dm (schemePower Y n).left) hB).app (complexDual BY) ≪≫
        (dmDerivedPullbackCompIso (sm J.left) u (dm (schemePower Y n).left) (dm (schemePower F n).left) hB).app ((dmStackDerivedPullback (sm pr(Y,n,k)) (dm Y.left) (dm (schemePower Y n).left)).obj (complexDual BY)) ≪≫
        ((dmStackDerivedPullback u (dm (schemePower F n).left) hB).mapIso (((dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left) (dm (schemePower F n).left)).app (complexDual BY)).symm ≪≫ eqToIso (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left => (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj (complexDual BY)) (hk k)) ≪≫ (dmDerivedPullbackCompIso (sm pr(Y,n,k)) (sm J.left) (dm Y.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).app (complexDual BY))).symm).hom) :
    pullbackToDual hB (dm (schemePower Y n).left) (u ≫ sm J.left) K ≫ complexDualMap z ≫ ψ =
      (dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).map φX.hom ≫
        (RelativeDmCotangentDescent (dm (schemePower Y n).left) hB bas hD (sm (schemePower Y n).hom) kq (u ≫ sm J.left) b ec LY N).val := by
  obtain ⟨huniq, hcmp, -⟩ :=
    bigJFixed_power_cotangent Y n PY LY hB hD kq N (u ≫ sm J.left) b ec ei
  have paste2 : ∀ {SB SK TB TK TL TKK G' : D[Bs]} (φs : SB ⟶ SK) (φs' : SK ⟶ SB) (cB : SB ⟶ TB)
      (cK : SK ⟶ TK) (tφ : TB ⟶ TK) (tu : TK ⟶ TL) (tx : TL ⟶ TKK) (tl : TB ⟶ TKK)
      (G : TKK ⟶ G') (Dk : SK ⟶ G') (_ : (cB ≫ tl) ≫ G = φs ≫ Dk) (_ : φs ≫ cK = cB ≫ tφ)
      (_ : tl = tφ ≫ tu ≫ tx) (_ : φs' ≫ φs = 𝟙 SK), (cK ≫ tu) ≫ tx ≫ G = Dk := by
    intro SB SK TB TK TL TKK G' φs φs' cB cK tφ tu tx tl G Dk main nat hl inv
    subst hl
    have h1 : φs ≫ ((cK ≫ tu) ≫ tx ≫ G) = φs ≫ Dk := by
      rw [← main]
      simp only [Category.assoc]
      rw [← Category.assoc φs cK, nat]
      simp only [Category.assoc]
    calc (cK ≫ tu) ≫ tx ≫ G = (φs' ≫ φs) ≫ ((cK ≫ tu) ≫ tx ≫ G) := by
          rw [inv, Category.id_comp]
      _ = φs' ≫ φs ≫ Dk := by rw [Category.assoc, h1]
      _ = Dk := by rw [← Category.assoc, inv, Category.id_comp]
  have paste3 : ∀ {O₁ O₂ O₃ O₄ X' G' : D[Bs]} (α : O₁ ⟶ O₂) (pt : O₂ ⟶ complexDual O₃)
      (pt' : O₁ ⟶ complexDual O₄) (vv : O₃ ⟶ O₄) (zz : X' ⟶ O₃) (ww : X' ⟶ O₄)
      (ψ' : complexDual X' ⟶ G') (rhs : O₁ ⟶ G') (_ : α ≫ pt = pt' ≫ complexDualMap vv)
      (_ : zz ≫ vv = ww) (_ : pt' ≫ complexDualMap ww ≫ ψ' = rhs),
      α ≫ pt ≫ complexDualMap zz ≫ ψ' = rhs := by
    intro O₁ O₂ O₃ O₄ X' G' α pt pt' vv zz ww ψ' rhs cd hzv hw'
    subst hzv hw'
    rw [complexDualMap_comp, ← Category.assoc α, cd]
    simp only [Category.assoc]
  have paste4 : ∀ {X' A₁ S A₂ W₀ W₁ W₂ : D[Bs]} (zz : X' ⟶ A₁) (σh : A₁ ⟶ S) (πk : S ⟶ A₂)
      (ww : X' ⟶ W₀) (c : W₀ ≅ W₁) (cj : W₁ ≅ W₂) (th : A₂ ≅ W₂) (tv : A₁ ⟶ W₁)
      (_ : zz ≫ σh ≫ πk = ww ≫ (c ≪≫ cj ≪≫ th.symm).hom)
      (_ : tv ≫ cj.hom = σh ≫ πk ≫ th.hom), zz ≫ tv ≫ c.inv = ww := by
    intro X' A₁ S A₂ W₀ W₁ W₂ zz σh πk ww c cj th tv hz' S1
    have t1 : tv = (σh ≫ πk ≫ th.hom) ≫ cj.inv := by
      rw [← S1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc zz ≫ tv ≫ c.inv = (zz ≫ σh ≫ πk) ≫ th.hom ≫ cj.inv ≫ c.inv := by
          rw [t1]
          simp only [Category.assoc]
      _ = ww := by
          rw [hz']
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
            Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have paste5 : ∀ {A B R' S' C' : D[schemeStack (schemePower F n).left]} (d : A ⟶ B) (r : B ⟶ R')
      (th : R' ⟶ S') (md : S' ⟶ C') (mi : C' ⟶ S') (mc : A ⟶ C') (mv : A ⟶ S')
      (_ : d ≫ r ≫ th ≫ md = mc) (_ : mv = mc ≫ mi) (_ : md ≫ mi = 𝟙 S'), mv = d ≫ r ≫ th := by
    intro A B R' S' C' d r th md mi mc mv h1 hmv h2
    subst hmv
    rw [← h1]
    simp only [Category.assoc]
    rw [h2]
    simp only [Category.comp_id]
  have paste6 : ∀ {A₁ W₁ W₂ S A₂ M₁ : D[Bs]} (tv : A₁ ⟶ W₁) (cjW : W₁ ⟶ W₂) (cjK : A₁ ⟶ M₁)
      (pv : M₁ ⟶ W₂) (σh : A₁ ⟶ S) (πk : S ⟶ A₂) (pd : M₁ ⟶ A₂) (pth : A₂ ⟶ W₂)
      (_ : tv ≫ cjW = cjK ≫ pv) (_ : σh ≫ πk = cjK ≫ pd) (_ : pv = pd ≫ pth),
      tv ≫ cjW = σh ≫ πk ≫ pth := by
    intro A₁ W₁ W₂ S A₂ M₁ tv cjW cjK pv σh πk pd pth nat hσ' hpv
    subst hpv
    rw [nat, ← Category.assoc σh, hσ', Category.assoc]
  have paste7 : ∀ {A B C' : D[Bs]} (a : A ⟶ B) (b' : B ⟶ A) (G : A ⟶ C') (Dd : B ⟶ C')
      (_ : a ≫ b' = 𝟙 A) (_ : b' ≫ G = Dd), G = a ≫ Dd := by
    intro A B C' a b' G Dd e1 fin
    subst fin
    rw [← Category.assoc, e1, Category.id_comp]
  have fin : (dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).map φX.inv ≫
      pullbackToDual hB (dm (schemePower Y n).left) (u ≫ sm J.left) K ≫ complexDualMap z ≫ ψ =
      (RelativeDmCotangentDescent (dm (schemePower Y n).left) hB bas hD (sm (schemePower Y n).hom) kq (u ≫ sm J.left) b ec LY N).val := by
    refine (huniq _ _).unique (fun k => ?_) hcmp
    have hi : IsIso (dualPullback (dm Y.left) (dm (schemePower Y n).left) (sm pr(Y,n,k)) BY) :=
      bigJFixed_dualPullback_isIso (dm (schemePower Y n).left) (dm Y.left) (sm pr(Y,n,k)) hBY
    have hmono : Mono (dualPullback (dm (schemePower Y n).left) (dm (schemePower F n).left) (sm J.left) ((dmStackDerivedPullback (sm pr(Y,n,k)) (dm Y.left) (dm (schemePower Y n).left)).obj BY)) :=
      @IsIso.mono_of_iso _ _ _ _ _ (bigJFixed_dualPullback_isIso (dm (schemePower F n).left) (dm (schemePower Y n).left) (sm J.left)
        (isBundleComplex_pullback (dm (schemePower Y n).left) (dm Y.left) (sm pr(Y,n,k)) hBY))
    obtain ⟨dinv, hd1, hd2⟩ := hi.out
    have hC := bigJFixed_dual_square_coordinate (dm (schemePower F n).left) (dm F.left) (dm (schemePower Y n).left) (dm Y.left)
      (sm pr(F,n,k)) (sm i.left) (sm J.left) (sm pr(Y,n,k)) (hk k) φY
      (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y n).left) bas bas (sm Y.hom) (sm (schemePower Y n).hom) (sm pr(Y,n,k)) (𝟙 _) ((bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom (WidePullback.π_arrow _ _)).some) PY LY).val
      φX.inv e he (ρ k) (hρ k) hmono
    obtain ⟨vk, hvk, hstar⟩ : ∃ v : complexDual K ⟶ (dmStackDerivedPullback (sm pr(Y,n,k)) (dm Y.left) (dm (schemePower Y n).left)).obj (complexDual BY),
        v ≫ dualPullback (dm Y.left) (dm (schemePower Y n).left) (sm pr(Y,n,k)) BY =
          complexDualMap ((dmStackDerivedPullback (sm pr(Y,n,k)) (dm Y.left) (dm (schemePower Y n).left)).map φY.hom ≫ (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y n).left) bas bas (sm Y.hom) (sm (schemePower Y n).hom) (sm pr(Y,n,k)) (𝟙 _) ((bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom (WidePullback.π_arrow _ _)).some) PY LY).val ≫ φX.inv) ∧
        (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).map v = dualPullback (dm (schemePower Y n).left) (dm (schemePower F n).left) (sm J.left) K ≫ ρ k ≫
          (((dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left) (dm (schemePower F n).left)).app (complexDual BY)).symm ≪≫ eqToIso (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left => (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj (complexDual BY)) (hk k)) ≪≫ (dmDerivedPullbackCompIso (sm pr(Y,n,k)) (sm J.left) (dm Y.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).app (complexDual BY)).hom :=
      ⟨complexDualMap ((dmStackDerivedPullback (sm pr(Y,n,k)) (dm Y.left) (dm (schemePower Y n).left)).map φY.hom ≫ (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y n).left) bas bas (sm Y.hom) (sm (schemePower Y n).hom) (sm pr(Y,n,k)) (𝟙 _) ((bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom (WidePullback.π_arrow _ _)).some) PY LY).val ≫ φX.inv) ≫ dinv,
        (Category.assoc _ _ _).trans ((congrArg (fun y => complexDualMap ((dmStackDerivedPullback (sm pr(Y,n,k)) (dm Y.left) (dm (schemePower Y n).left)).map φY.hom ≫ (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y n).left) bas bas (sm Y.hom) (sm (schemePower Y n).hom) (sm pr(Y,n,k)) (𝟙 _) ((bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom (WidePullback.π_arrow _ _)).some) PY LY).val ≫ φX.inv) ≫ y) hd2).trans
          (Category.comp_id _)),
        paste5 _ _ _ _ _ _ _ hC (CategoryTheory.Functor.map_comp _ _ _)
          ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
            ((congrArg (fun y => (dmStackDerivedPullback (sm J.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).map y) hd1).trans (CategoryTheory.Functor.map_id _ _)))⟩
    have hpv := (congrArg (fun y => (dmStackDerivedPullback u (dm (schemePower F n).left) hB).map y) (hstar.trans (Category.assoc _ _ _).symm)).trans
      (CategoryTheory.Functor.map_comp _ _ _)
    have S1 := paste6 _ _ _ _ _ _ _ _ ((dmDerivedPullbackCompIso (sm J.left) u (dm (schemePower Y n).left) (dm (schemePower F n).left) hB).hom.naturality vk) (hσ k) hpv
    have hzv := paste4 z σ.hom (biproduct.π _ k) (w k) _ _
      ((dmStackDerivedPullback u (dm (schemePower F n).left) hB).mapIso (((dmDerivedPullbackCompIso (sm i.left) (sm pr(F,n,k)) (dm Y.left) (dm F.left) (dm (schemePower F n).left)).app (complexDual BY)).symm ≪≫ eqToIso (congrArg (fun c : rep (schemePower F n).left ⟶ rep Y.left => (dmStackDerivedPullback c (dm Y.left) (dm (schemePower F n).left)).obj (complexDual BY)) (hk k)) ≪≫ (dmDerivedPullbackCompIso (sm pr(Y,n,k)) (sm J.left) (dm Y.left) (dm (schemePower Y n).left) (dm (schemePower F n).left)).app (complexDual BY)))
      _ (hz k) S1
    have cd := bigJFixed_coordinate_dual (dm Y.left) (dm (schemePower Y n).left) hB (u ≫ sm J.left) (sm pr(Y,n,k))
      ((dmStackDerivedPullback (sm pr(Y,n,k)) (dm Y.left) (dm (schemePower Y n).left)).map φY.hom ≫ (RelativeDmCotangentDescent (dm Y.left) (dm (schemePower Y n).left) bas bas (sm Y.hom) (sm (schemePower Y n).hom) (sm pr(Y,n,k)) (𝟙 _) ((bigJFixed_cotan_cell pr(Y,n,k) Y.hom (schemePower Y n).hom (WidePullback.π_arrow _ _)).some) PY LY).val ≫ φX.inv) vk hvk
    have main := paste3 _ _ _ _ z (w k) ψ _ cd hzv (hw k)
    refine paste2 _ ((dmStackDerivedPullback ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) (dm Y.left) hB).map φY.inv) _ _ _ _ _ _ _ _ main
      ((dmDerivedPullbackCompIso (sm pr(Y,n,k)) (u ≫ sm J.left) (dm Y.left) (dm (schemePower Y n).left) hB).hom.naturality φY.hom) ?_ ?_
    · exact (CategoryTheory.Functor.map_comp _ _ _).trans
        (congrArg (fun y => _ ≫ y) (CategoryTheory.Functor.map_comp _ _ _))
    · exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
        ((congrArg (fun y => (dmStackDerivedPullback ((u ≫ sm J.left) ≫ sm pr(Y,n,k)) (dm Y.left) hB).map y) φY.inv_hom_id).trans (CategoryTheory.Functor.map_id _ _))
  have e1 : (dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).map φX.hom ≫ (dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).map φX.inv = 𝟙 _ :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg (fun y => (dmStackDerivedPullback (u ≫ sm J.left) (dm (schemePower Y n).left) hB).map y) φX.hom_inv_id).trans (CategoryTheory.Functor.map_id _ _))
  exact paste7 _ _ _ _ e1 fin

end HodgeAtoms
