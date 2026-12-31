module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_inputs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_scalar
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_zero
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_ideal
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.embedding_chart_id
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.terminal_factor
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_axis
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_symbol
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_sum
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "S(" Q "," x "," b ")" =>
  ((Scheme.Modules.pullbackId (x).base).hom.app ((Q).pullback x).obj).app ⊤
    (((Q).pullbackIso x).hom.app (op (Over.mk (𝟙 x))) b)
set_option quotPrecheck false in
local notation "K(" j "," s ")" =>
  Scheme.Modules.Hom.app (j).conormalObjIsoPullbackKer.inv ⊤
    (Scheme.Hom.pullbackSections j (j).ker.sheaf ⊤ s)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

theorem coneSpecialization_firstDiagram {K : Type} [Field K] {W Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {hW : IsSeparatedDMFiniteType W} {d : ℕ}
    {N : StackFiniteLocallyFreeModule W.X} (ν : StackConormalSurjection w.left N)
    (G : NormalConeEmbeddingInBundle w hW d N)
    (G' : NormalConeEmbeddingInBundle w hW d (stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N))
    (he : HEq G G')
    (hG : G'.IsInducedBy (𝟙 Z.X.toSchPseudofunctor)
      (λ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≪≫
       (ρ_ (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left)).symm) ν)
    {R S ι κ A : Type} [CommRing R] [CommRing S] [CommRing A] [Fintype ι]
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of R))) Z.X)
    (et : IsRepresentableWith (HoldsViaSome @Etale) t)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t)
    (x : W.X.toSchPseudofunctor.CoGrothendieck) [IsAffine x.base]
    (j : StackInGroupoids.Hom (schemeStack x.base) W.X)
    (hj : (j.app ⟨op x.base⟩).toFunctor.obj ⟨⟨𝟙 x.base⟩⟩ = x.fiber)
    (δ : (map w.left).obj x ⟶ schemePointObject t)
    (hi : AlgebraicGeometry.IsClosedImmersion (show x.base ⟶ Spec (.of R) from δ.base))
    (hδ : Nonempty (IsTerminal (CostructuredArrow.mk δ)))
    (J : Ideal R) (b : ι → N.carrier.val.obj (op x)) (gen : ι → R)
    (e : S ≃+* Γ(x.base, ⊤)) (a₀ : κ → R) (a₁ : κ → S) :
    let B : ClosedBaseChangeChart w.left := ⟨Spec (.of R),t,x,δ,hi,hδ⟩
    let i := B.immersion
    let Q := MvPolynomial ι S
    let D := G.deformation
    ∀ (_ : (i.ker.ideal ⟨⊤,isAffineOpen_top (Spec (.of R))⟩).map (Scheme.ΓSpecIso (.of R)).hom.hom = J)
      (_ : ∀ y, i.appTop ((Scheme.ΓSpecIso (.of R)).inv (a₀ y)) = e (a₁ y))
      (_ : ∀ m, ∃ (θ : Γ((N.pullback x).dual.obj, ⊤)) (s : Γ(i.ker.sheaf, ⊤)),
        (∀ l, (verticalEvaluation (N.pullback x) S(N,x,b l)).app ⊤ θ =
          if m = l then (1 : Γ(x.base, ⊤)) else 0) ∧
        i.ker.sheafι.app ⊤ s = (Scheme.ΓSpecIso (.of R)).inv (gen m) ∧
        (ν.map B ht).app ⊤ θ = -K(i,s))
      (v : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) G.bundle.total)
      (k : (map G.bundle.proj).obj (schemePointObject v) ⟶ x)
      (_ : k.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ x.base.isoSpec.inv)
      (_ : Nonempty (IsTerminal (CostructuredArrow.mk k)))
      (_ : ∀ {y : W.X.toSchPseudofunctor.CoGrothendieck} [IsAffine y.base]
        (γ : y ⟶ (map G.bundle.proj).obj (schemePointObject v)),
        N.carrier.val.map γ.op (G.bundle.universal.1 (op (schemePointObject v))) =
          -(∑ l, γ.base.appTop ((Scheme.ΓSpecIso (.of Q)).inv (MvPolynomial.X l)) •
            (show N.carrier.val.obj (op y) from N.carrier.val.map (γ ≫ k).op (b l))))
      (CE : ClosedSubstack Z.X) (f : R →+* A)
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of R)),
        CE.objects.prop ⟨op Y⟩ ((t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of A), z ≫ Spec.map (CommRingCat.ofHom f) = y),
      let H := extendedReesAlgebra J
      let t := extendedReesAlgebra.param J
      let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
      let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
      ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
        (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) Z.X)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
        (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec (.of K))))
        (_ : u.vcomp D.parameter = schemeStackMap p)
        (_ : p.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
        (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
          CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
            ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
        ∃ (c : Q →+* J.AssociatedGraded)
          (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
          (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
          (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) G.embed.left v),

            (∀ y, c (MvPolynomial.C (a₁ y)) = algebraMap R J.AssociatedGraded (a₀ y)) ∧
            (∀ m, ∃ hm, c (MvPolynomial.X m) = Ideal.AssociatedGraded.mk J 1 ⟨gen m,hm⟩) := by
  intro B i Q D ej base inputs v k kb kt ev CE f cut
  obtain ⟨χ,_,charts⟩ := exists_embedding_chart_id ν G G' (stackFiniteLocallyFree_pullback_id_eq N).symm he hG
  obtain ⟨s,hs,a,sq,hp,c,_,hc,_,_,_,_,n,_,hb,φ,term,hφ,val⟩ := charts B et ht rfl j hj
  let z := schemePointObject c
  let p := (coGrothendieckMapIso χ).hom.app z
  obtain ⟨l,hl,_,cart⟩ := coneSpecialization_terminalFactor G.embed.left G.embedClosed G.bundle.proj
    D.zeroProjection.left (coGrothendieckMapIso χ) c v n term k kt
  have pb : p.base = 𝟙 z.base :=
    (congrArg (fun a => a.base) (coGrothendieckMapIso_hom_app χ z)).trans
      (Pseudofunctor.CoGrothendieck.ι_map_base _ _ _)
  have lb : l.base ≫ k.base = i.normalConeToBase := by
    have h : l.base ≫ k.base = p.base ≫ n.base := congrArg (fun m => m.base) hl
    erw [h,pb,Category.id_comp]
    exact hb
  let r := fun m : ι => l.base.appTop ((Scheme.ΓSpecIso (.of Q)).inv (MvPolynomial.X m))
  have : IsAffine ((map G.bundle.proj).obj ((map G.embed.left).obj z)).base :=
    isAffine_of_isAffineHom i.normalConeToBase
  have hv := coneSpecialization_axisSum G.bundle l k p n hl φ val b r (by
    have h := ev ((map G.bundle.proj).map l)
    simp only [pb,Scheme.Hom.id_appTop]
    exact h)
  let u : Over.mk n.base ⟶ Over.mk i.normalConeToBase :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans hb.symm)
  let u' : Over.mk i.normalConeToBase ⟶ Over.mk n.base :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans hb)
  have hu : u' ≫ u = 𝟙 _ := by ext; exact Category.id_comp _
  have hφ' : φ.left = u.left ≫ (normalConeToTotalSpace i (N.pullback x) (ν.map B ht)).left := by
    rw [eqToHom_refl,Category.id_comp] at hφ
    exact hφ.trans (Category.id_comp _).symm
  refine coneSpecialization_polynomialAxis D i (Z.str ((t.app ⟨op _⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩))
    t et J s hs a c sq hp ⟨hc⟩ ej G.embed.left v l.base cart CE f cut
    (fun d => (∀ y, d (MvPolynomial.C (a₁ y)) = algebraMap R J.AssociatedGraded (a₀ y)) ∧
      ∀ m, ∃ hm, d (MvPolynomial.X m) = Ideal.AssociatedGraded.mk J 1 ⟨gen m,hm⟩) ?_
  intro d scalar symbol
  constructor
  · intro y
    apply scalar
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,base,
      ← coneSpecialization_firstScalar (σ := ι) e k.base kb]
    exact ConcreteCategory.congr_hom ((Scheme.Hom.comp_appTop _ _).symm.trans
      (congrArg Scheme.Hom.appTop lb)) _
  · intro m
    obtain ⟨θ,t',hd,ht',hq⟩ := inputs m
    refine coneSpecialization_axisSymbol N n i (ν.map B ht) u φ hφ' b r hv m θ hd u' hu J _ _ t' ht' hq ?_
    change ∀ y, (𝟙 _ : (Over.mk i.normalConeToBase).left ⟶ _).appTop (r m) = _ → _
    rw [Scheme.Hom.id_appTop]
    exact symbol _
end HodgeAtoms.Stack
