module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.chowDimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.complement_dimension.closed_chart
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.complement_dimension.scheme_bound
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.atlas_dim_le
import Mathlib.Topology.KrullDimension
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.AlgebraicGeometry.Cohomology.KunnethLowDegree.DirectImage
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The count of dimensions in the torsor complement bound: if `dim W = n + dm` is bounded by
`dim U + (dm - c)` and `dim U ≤ d`, with `d - n < c ≤ dm` and `0 ≤ n + dm`, then False. -/
private lemma complement_dimension_false_det {x y : WithBot ℕ∞} {d n : ℤ} {dm c : ℕ}
    (hd : 0 ≤ d) (hx : x = WithBot.some (Int.toNat (n + (dm : ℤ)) : ℕ∞))
    (hxy : x ≤ y + (((dm - c : ℕ) : ℕ∞) : WithBot ℕ∞))
    (hy : y ≤ ((d.toNat : ℕ∞) : WithBot ℕ∞))
    (hc : c ≤ dm) (hst : d - n < (c : ℤ)) (hk : 0 ≤ n + (dm : ℤ)) : False := by
  have h1 : x ≤ ((d.toNat : ℕ∞) : WithBot ℕ∞) + (((dm - c : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    hxy.trans (add_le_add hy le_rfl)
  rw [hx] at h1
  have h2 : ((Int.toNat (n + (dm : ℤ)) : ℕ) : ℕ∞) ≤ ((d.toNat + (dm - c) : ℕ) : ℕ∞) := by
    exact_mod_cast h1
  have h2' : Int.toNat (n + (dm : ℤ)) ≤ d.toNat + (dm - c) := by exact_mod_cast h2
  have h3 : ((dm - c : ℕ) : ℤ) = (dm : ℤ) - c := by omega
  omega

/-- A closed chart of a closed substack `Z₀` in an étale atlas `a`, retaining the point
isomorphism: the chart point in `Z₀` is the atlas point over the chart inclusion. -/
theorem exists_closed_chart_point_iso {B : Scheme.{u}} (Z : StackOver B)
    (Z₀ : ClosedSubstack Z.X) {U : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) Z.X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    ∃ (V' : Scheme.{u}) (j : V' ⟶ U) (b : StackInGroupoids.Hom (schemeStack V') Z₀.toStack),
      AlgebraicGeometry.IsClosedImmersion j ∧
      IsRepresentableWith (HoldsViaSome @Etale) b ∧
      IsRepresentableWith (HoldsViaSome @Surjective) b ∧
      ∃ y : Z.X.toSchPseudofunctor.obj ⟨op V'⟩, Z₀.objects.prop ⟨op V'⟩ y ∧
        Nonempty (y ≅ (a.app ⟨op V'⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V' ⟶ U)) from ⟨⟨j⟩⟩)) := by
  letI : Z₀.objects.IsClosedUnderIsomorphisms := Z₀.isClosedUnderIsomorphisms
  letI : Z₀.objects.IsClosedUnderMapObj := Z₀.isClosedUnderMapObj
  let P := Z₀.objects
  letI hPiso : P.IsClosedUnderIsomorphisms := Z₀.isClosedUnderIsomorphisms
  let hStack : P.fullsubcategory.IsStack Scheme.fppfTopology := Z₀.isStack
  obtain ⟨R, hR⟩ := IsClosedImmersion.exists_spaceRep (X := Z₀.toStack) (Y := Z.X)
    (i := Z₀.objects.ι) Z₀.isClosedImmersion U a
  let V' := hR.rep.pullback (𝟙 (yoneda.obj U))
  let j := hR.rep.snd (𝟙 (yoneda.obj U))
  have pb : IsPullback (hR.rep.fst (𝟙 (yoneda.obj U))) (yoneda.map j)
      R.toBase (𝟙 (yoneda.obj U)) := hR.rep.isPullback (𝟙 (yoneda.obj U))
  let e : yoneda.obj V' ≅ R.space :=
    pb.isoIsPullback R.space (yoneda.obj U) (IsPullback.id_horiz R.toBase)
  have he : e.hom ≫ R.toBase = yoneda.map j :=
    pb.isoIsPullback_hom_snd R.space (yoneda.obj U) (IsPullback.id_horiz R.toBase)
  let V := U
  let Z'_X : StackInGroupoids.{u} :=
    ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid Z.X P, hStack⟩
  let Z' : StackOver B :=
    ⟨Z'_X, Pseudofunctor.StrongTrans.vcomp P.ι Z.toBase⟩
  let iotaZ : Z'_X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor := P.ι
  have hdisc_sub : ∀ {Q : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj ⟨b⟩} (m₁ m₂ : x ⟶ y), m₁ = m₂ := by
    intro Q b x y m₁ m₂
    cases b with | op b => exact Subsingleton.elim _ _
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  have hff : ∀ b : Scheme.{u}ᵒᵖ, (iotaZ.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)
  have hcomp_nat_hom : ∀ {U₀ : Scheme.{u}}
      (f : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U₀).toSchPseudofunctor.obj ⟨b⟩),
      ((f ≫ iotaZ).naturality u.toLoc).hom.toNatTrans.app x =
        (iotaZ.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).hom.toNatTrans.app x) := by
    intro U₀ f b b' u x
    exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app f iotaZ u.toLoc x).trans
      (Category.comp_id _)
  have hcomp_nat_inv : ∀ {U₀ : Scheme.{u}}
      (f : (schemeStack U₀).toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U₀).toSchPseudofunctor.obj ⟨b⟩),
      ((f ≫ iotaZ).naturality u.toLoc).inv.toNatTrans.app x =
        (iotaZ.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).inv.toNatTrans.app x) := by
    intro U₀ f b b' u x
    have h2' : (f.naturality u.toLoc).hom.toNatTrans.app x ≫
        (f.naturality u.toLoc).inv.toNatTrans.app x = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app x) (f.naturality u.toLoc).hom_inv_id
    let e1 := (Cat.Hom.toNatIso ((f ≫ iotaZ).naturality u.toLoc)).app x
    have hcomp : e1.hom ≫ (iotaZ.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).inv.toNatTrans.app x) = 𝟙 _ := by
      change ((f ≫ iotaZ).naturality u.toLoc).hom.toNatTrans.app x ≫ _ = 𝟙 _
      rw [hcomp_nat_hom]
      exact (CategoryTheory.Functor.map_comp (iotaZ.app ⟨b'⟩).toFunctor _ _).symm.trans
        ((congrArg (iotaZ.app ⟨b'⟩).toFunctor.map h2').trans
          (CategoryTheory.Functor.map_id (iotaZ.app ⟨b'⟩).toFunctor _))
    exact (Category.comp_id e1.inv).symm.trans
      ((congrArg (e1.inv ≫ ·) hcomp).symm.trans
        ((Category.assoc e1.inv e1.hom _).symm.trans
          ((congrArg (· ≫ _) e1.inv_hom_id).trans (Category.id_comp _))))
  let jMap : (schemeStack V').toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)
  let jA : StackInGroupoids.Hom (schemeStack V') Z.X := jMap ≫ a
  have hpt_eq : ∀ {W₀ : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack W₀).toSchPseudofunctor.obj ⟨b⟩},
      pt (yoneda.obj W₀) x = pt (yoneda.obj W₀) y → x = y := by
    intro W₀ b x y h
    rcases x with ⟨⟨fx⟩⟩
    rcases y with ⟨⟨fy⟩⟩
    exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W₀)))) h
  have hmem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack V').toSchPseudofunctor.obj T),
      P.prop T ((jA.app T).toFunctor.obj w) := by
    rintro ⟨b⟩ ⟨⟨f⟩⟩
    have : (P.prop ⟨b⟩).IsClosedUnderIsomorphisms :=
      hPiso.isClosedUnderIsomorphisms ⟨b⟩
    let c := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨e.hom.app b f⟩⟩)
    have hcsnd : c.snd = (jMap.app ⟨b⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (b.unop ⟶ V')) from ⟨⟨f⟩⟩) := by
      apply hpt_eq
      change R.toBase.app b (e.hom.app b f) = f ≫ j
      have hhe := congrArg (fun η => η.app b f) he
      simpa using hhe
    have hiso : (iotaZ.app ⟨b⟩).toFunctor.obj c.fst ≅
        (jA.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ V')) from ⟨⟨f⟩⟩) :=
      c.iso ≪≫ (a.app ⟨b⟩).toFunctor.mapIso (eqToIso hcsnd)
    exact (P.prop ⟨b⟩).prop_of_iso hiso c.fst.property
  let a' : (schemeStack V').toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor :=
    IntegralSubstack.fullSubstackLift P hStack jA hmem
  have hrep_transport : ∀ (Q : BaseHomProperty.{u}),
      IsRepresentableWith Q a → IsRepresentableWith Q a' := by
    intro Q hQ
    refine ⟨(schemeStack V').isGroupoid, Z'_X.isGroupoid, fun T t => ?_⟩
    obtain ⟨RA, hRA⟩ := hQ.2.2 T (t ≫ iotaZ)
    let forward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (a'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ iotaZ).app ⟨b⟩).toFunctor :=
      { obj := fun c =>
          ⟨(jMap.app ⟨b⟩).toFunctor.obj c.fst, c.snd, (iotaZ.app ⟨b⟩).toFunctor.mapIso c.iso⟩
        map := fun k =>
          ⟨(jMap.app ⟨b⟩).toFunctor.map k.fst, k.snd,
            (CategoryTheory.Functor.map_comp (iotaZ.app ⟨b⟩).toFunctor _ _).symm.trans
              ((congrArg (iotaZ.app ⟨b⟩).toFunctor.map k.w).trans
                (CategoryTheory.Functor.map_comp (iotaZ.app ⟨b⟩).toFunctor _ _))⟩
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _ }
    have hReq : ∀ b, (R.equiv b).IsEquivalence := R.isEquivalence
    let E (b : Scheme.{u}ᵒᵖ) := (R.equiv b).asEquivalence
    let qObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ iotaZ).app ⟨b⟩).toFunctor) :
        CategoricalPullback (iotaZ.app ⟨b⟩).toFunctor (a.app ⟨b⟩).toFunctor :=
      ⟨(t.app ⟨b⟩).toFunctor.obj d.snd, d.fst, d.iso.symm⟩
    let rObj (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ iotaZ).app ⟨b⟩).toFunctor) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
      (E b).inverse.obj (qObj b d)
    let uW (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ iotaZ).app ⟨b⟩).toFunctor) :
        (schemeStack V').toSchPseudofunctor.obj ⟨b⟩ :=
      ⟨⟨e.inv.app b (pt R.space (rObj b d))⟩⟩
    have hj_eq : ∀ (b : Scheme.{u}ᵒᵖ)
        (d : CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ iotaZ).app ⟨b⟩).toFunctor),
        (jMap.app ⟨b⟩).toFunctor.obj (uW b d) = d.fst := by
      intro b d
      apply hpt_eq
      change (yoneda.map j).app b (e.inv.app b (pt R.space (rObj b d))) = pt (yoneda.obj V) d.fst
      have hhe := congrArg (fun η => η.app b (e.inv.app b (pt R.space (rObj b d)))) he.symm
      have hinv : e.hom.app b (e.inv.app b (pt R.space (rObj b d))) = pt R.space (rObj b d) :=
        congrArg (fun η => η.app b (pt R.space (rObj b d))) e.inv_hom_id
      have hcounit : pt (yoneda.obj V) ((R.equiv b).obj (rObj b d)).snd = pt (yoneda.obj V) d.fst :=
        hom_eq (yoneda.obj V) ((E b).counitIso.app (qObj b d)).hom.snd
      have hmk : (⟨⟨pt R.space (rObj b d)⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) = rObj b d := by
        rcases rObj b d with ⟨⟨x⟩⟩
        rfl
      calc (yoneda.map j).app b (e.inv.app b (pt R.space (rObj b d)))
          = R.toBase.app b (e.hom.app b (e.inv.app b (pt R.space (rObj b d)))) := hhe
        _ = R.toBase.app b (pt R.space (rObj b d)) := congrArg (R.toBase.app b) hinv
        _ = pt (yoneda.obj V) ((R.equiv b).obj (rObj b d)).snd :=
            congrArg (fun z => pt (yoneda.obj V) ((R.equiv b).obj z).snd) hmk
        _ = pt (yoneda.obj V) d.fst := hcounit
    let backward (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ iotaZ).app ⟨b⟩).toFunctor ⥤
          CategoricalPullback (a'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun d =>
          ⟨uW b d, d.snd, (hff b).preimageIso
            ((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso)⟩
        map := fun {d₁ d₂} k =>
          have hkw : (a.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom =
              d₁.iso.hom ≫ (iotaZ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) := k.w
          have hq : qObj b d₁ ⟶ qObj b d₂ :=
            { fst := (t.app ⟨b⟩).toFunctor.map k.snd
              snd := k.fst
              w := by
                show (iotaZ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv =
                  d₁.iso.inv ≫ (a.app ⟨b⟩).toFunctor.map k.fst
                have h1 : d₁.iso.inv ≫ (d₁.iso.hom ≫ (iotaZ.app ⟨b⟩).toFunctor.map
                    ((t.app ⟨b⟩).toFunctor.map k.snd)) ≫ d₂.iso.inv =
                    (iotaZ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd) ≫ d₂.iso.inv :=
                  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d₂.iso.inv)
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ _) d₁.iso.inv_hom_id).trans (Category.id_comp _))))
                have h2 : d₁.iso.inv ≫ ((a.app ⟨b⟩).toFunctor.map k.fst ≫ d₂.iso.hom) ≫ d₂.iso.inv =
                    d₁.iso.inv ≫ (a.app ⟨b⟩).toFunctor.map k.fst :=
                  congrArg (d₁.iso.inv ≫ ·)
                    ((Category.assoc _ _ _).trans
                      ((congrArg (_ ≫ ·) d₂.iso.hom_inv_id).trans (Category.comp_id _)))
                exact h1.symm.trans
                  ((congrArg (fun x => d₁.iso.inv ≫ x ≫ d₂.iso.inv) hkw.symm).trans h2) }
          have hr : pt R.space (rObj b d₁) = pt R.space (rObj b d₂) :=
            hom_eq R.space ((E b).inverse.map hq)
          have hu : uW b d₁ = uW b d₂ := by
            change (⟨⟨e.inv.app b (pt R.space (rObj b d₁))⟩⟩ :
              ULift.{u + 1} (Discrete (b.unop ⟶ V'))) = ⟨⟨e.inv.app b (pt R.space (rObj b d₂))⟩⟩
            rw [hr]
          { fst := eqToHom hu
            snd := k.snd
            w := (hff b).map_injective (by
              rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
              dsimp only [CategoryTheory.Functor.FullyFaithful.preimageIso]
              rw [(hff b).map_preimage, (hff b).map_preimage]
              change (a.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hu)) ≫
                  ((a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d₂)) ≫ d₂.iso.hom) =
                ((a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d₁)) ≫ d₁.iso.hom) ≫
                  (iotaZ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
              exact (Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ d₂.iso.hom)
                  ((CategoryTheory.Functor.map_comp (a.app ⟨b⟩).toFunctor _ _).symm.trans
                    ((congrArg (a.app ⟨b⟩).toFunctor.map (hdisc_sub _ _)).trans
                      (CategoryTheory.Functor.map_comp (a.app ⟨b⟩).toFunctor _ _)))).trans
                  ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) hkw).trans (Category.assoc _ _ _).symm)))) }
        map_id := fun _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _
        map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _ }
    let pbEquivW (b : Scheme.{u}ᵒᵖ) :
        CategoricalPullback (a'.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ≌
          CategoricalPullback (a.app ⟨b⟩).toFunctor ((t ≫ iotaZ).app ⟨b⟩).toFunctor :=
      { functor := forward b
        inverse := backward b
        unitIso := NatIso.ofComponents (fun c => by
          have hcfst : c.fst = uW b ((forward b).obj c) := by
            rcases c with ⟨⟨⟨f⟩⟩, s, iso⟩
            let d := (forward b).obj ⟨⟨⟨f⟩⟩, s, iso⟩
            let z := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
              ⟨⟨e.hom.app b f⟩⟩)
            have hzsnd : z.snd = d.fst := by
              apply hpt_eq
              change R.toBase.app b (e.hom.app b f) = f ≫ j
              have hhe := congrArg (fun η => η.app b f) he
              simpa using hhe
            let m : z ⟶ qObj b d :=
              { fst := (hff b).preimage
                  (z.iso.hom ≫ (a.app ⟨b⟩).toFunctor.map (eqToHom hzsnd) ≫
                    (iotaZ.app ⟨b⟩).toFunctor.map iso.hom)
                snd := eqToHom hzsnd
                w := by
                  show (iotaZ.app ⟨b⟩).toFunctor.map ((hff b).preimage _) ≫
                      ((iotaZ.app ⟨b⟩).toFunctor.mapIso iso).inv =
                    z.iso.hom ≫ (a.app ⟨b⟩).toFunctor.map (eqToHom hzsnd)
                  exact (congrArg (· ≫ _) ((hff b).map_preimage _)).trans
                    ((Category.assoc _ _ _).trans
                      (congrArg (z.iso.hom ≫ ·)
                        ((Category.assoc _ _ _).trans
                          ((congrArg (_ ≫ ·) ((iotaZ.app ⟨b⟩).toFunctor.mapIso iso).hom_inv_id).trans
                            (Category.comp_id _))))) }
            let m' : (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
                ⟨⟨e.hom.app b f⟩⟩) ⟶ (R.equiv b).obj (rObj b d) :=
              m ≫ ((E b).counitIso.app (qObj b d)).inv
            have hreq : e.hom.app b f = pt R.space (rObj b d) :=
              hom_eq R.space ((R.equiv b).preimage m')
            have hfeq : f = e.inv.app b (pt R.space (rObj b d)) := by
              rw [← hreq]
              exact (congrArg (fun η => η.app b f) e.hom_inv_id).symm
            exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ V')))) hfeq
          refine CategoricalPullback.mkIso (eqToIso hcfst) (Iso.refl _) ?_
          apply (hff b).map_injective
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          change (a.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              (iotaZ.app ⟨b⟩).toFunctor.map ((hff b).preimage
                (X := (a'.app ⟨b⟩).toFunctor.obj (uW b ((forward b).obj c)))
                (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
                (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b ((forward b).obj c))) ≪≫
                  ((forward b).obj c).iso).hom)) =
            (iotaZ.app ⟨b⟩).toFunctor.map c.iso.hom ≫
              (iotaZ.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 c.snd))
          have hmp := (hff b).map_preimage
            (X := (a'.app ⟨b⟩).toFunctor.obj (uW b ((forward b).obj c)))
            (Y := (t.app ⟨b⟩).toFunctor.obj c.snd)
            (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b ((forward b).obj c))) ≪≫
              ((forward b).obj c).iso).hom)
          rw [hmp, CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
          change (a.app ⟨b⟩).toFunctor.map ((jMap.app ⟨b⟩).toFunctor.map (eqToHom hcfst)) ≫
              ((a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b ((forward b).obj c))) ≫
                (iotaZ.app ⟨b⟩).toFunctor.map c.iso.hom) =
            (iotaZ.app ⟨b⟩).toFunctor.map c.iso.hom
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _)
              ((CategoryTheory.Functor.map_comp (a.app ⟨b⟩).toFunctor _ _).symm.trans
                ((congrArg (a.app ⟨b⟩).toFunctor.map (hdisc_sub _ _)).trans
                  (CategoryTheory.Functor.map_id (a.app ⟨b⟩).toFunctor _)))).trans
              (Category.id_comp _))) (by
          intro c₁ c₂ k
          apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _)
        counitIso := NatIso.ofComponents (fun d =>
          CategoricalPullback.mkIso (eqToIso (hj_eq b d)) (Iso.refl _) (by
            change (a.app ⟨b⟩).toFunctor.map (eqToHom (hj_eq b d)) ≫ d.iso.hom =
              (iotaZ.app ⟨b⟩).toFunctor.map ((hff b).preimage
                (X := (a'.app ⟨b⟩).toFunctor.obj (uW b d))
                (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
                (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso).hom)) ≫
                ((t ≫ iotaZ).app ⟨b⟩).toFunctor.map (𝟙 d.snd)
            have hmp := (hff b).map_preimage
              (X := (a'.app ⟨b⟩).toFunctor.obj (uW b d))
              (Y := (t.app ⟨b⟩).toFunctor.obj d.snd)
              (((a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hj_eq b d)) ≪≫ d.iso).hom)
            rw [hmp, CategoryTheory.Functor.map_id]
            exact (Category.comp_id _).symm)) (by
          intro d₁ d₂ k
          apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _) }
    have hForwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u ⋙ forward b' ≅
          forward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ iotaZ) u := by
      intro b b' u
      refine NatIso.ofComponents (fun c =>
        CategoricalPullback.mkIso ((Cat.Hom.toNatIso (jMap.naturality u.toLoc)).app c.fst)
          (Iso.refl _) ?_) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact hdisc_sub _ _)
      change (a.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ iotaZ) u).obj ((forward b).obj c)).iso.hom =
        (iotaZ.app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u).obj c).iso.hom) ≫
          ((t ≫ iotaZ).app ⟨b'⟩).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
      refine Eq.trans ?_ (Category.comp_id _).symm
      have hlift : (iotaZ.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) =
          (jA.naturality u.toLoc).hom.toNatTrans.app c.fst :=
        (P.prop ⟨b'⟩).fullyFaithfulι.map_preimage
          (X := (((schemeStack V').toSchPseudofunctor.map u.toLoc ≫ a'.app ⟨b'⟩).toFunctor.obj c.fst))
          (Y := ((a'.app ⟨b⟩ ≫ Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst))
          ((jA.naturality u.toLoc).hom.toNatTrans.app c.fst)
      have h2 : (iotaZ.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) =
          (a.app ⟨b'⟩).toFunctor.map ((jMap.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (a.naturality u.toLoc).hom.toNatTrans.app ((jMap.app ⟨b⟩).toFunctor.obj c.fst) :=
        hlift.trans (Pseudofunctor.StrongTrans.comp_naturality_hom_app jMap a u.toLoc c.fst)
      have h3 : (iotaZ.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
          ((t ≫ iotaZ).naturality u.toLoc).inv.toNatTrans.app c.snd :=
        (hcomp_nat_inv t u c.snd).symm
      rw [h2fp a (t ≫ iotaZ) u ((forward b).obj c), h2fp a' t u c]
      have hrhs : (iotaZ.app ⟨b'⟩).toFunctor.map
          ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
            (Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c.snd) =
          (iotaZ.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
            (iotaZ.app ⟨b'⟩).toFunctor.map
              ((Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫
            (iotaZ.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app c.snd) :=
        (CategoryTheory.Functor.map_comp (iotaZ.app ⟨b'⟩).toFunctor _ _).trans
          (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_comp (iotaZ.app ⟨b'⟩).toFunctor _ _))
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h2.symm).trans
          (congrArg (fun x =>
            (iotaZ.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst) ≫
              (iotaZ.app ⟨b'⟩).toFunctor.map
                ((Z'_X.toSchPseudofunctor.map u.toLoc).toFunctor.map c.iso.hom) ≫ x)
            h3.symm))).trans hrhs.symm
    have hBackwardNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a (t ≫ iotaZ) u ⋙ backward b' ≅
          backward b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u := fun u =>
      (CategoryTheory.Functor.leftUnitor _).symm ≪≫
        CategoryTheory.Functor.isoWhiskerRight (pbEquivW _).counitIso.symm _ ≪≫
        CategoryTheory.Functor.associator _ _ _ ≪≫
        CategoryTheory.Functor.isoWhiskerLeft (backward _)
          ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (hForwardNat u).symm (backward _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t u)
              (pbEquivW _).unitIso.symm ≪≫
            CategoryTheory.Functor.rightUnitor _)
    let SW : SpaceRep a' t :=
      { space := RA.space
        isAlgebraicSpace := RA.isAlgebraicSpace
        equiv := fun b => RA.equiv b ⋙ backward b
        isEquivalence := fun b =>
          have := RA.isEquivalence b
          ((RA.equiv b).asEquivalence.trans (pbEquivW b).symm).isEquivalence_functor
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (RA.naturality u) (backward _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (RA.equiv _) (hBackwardNat u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    have hbase : SW.toBase = RA.toBase := by
      ext b x
      rfl
    exact ⟨SW, hbase.symm ▸ hRA⟩
  let y : Z₀.objects.fullsubcategory.obj ⟨op V'⟩ := (a'.app ⟨op V'⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (V' ⟶ V')) from ⟨⟨𝟙 V'⟩⟩)
  have hy_eq : y.obj = (a.app ⟨op V'⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (V' ⟶ U)) from ⟨⟨j⟩⟩) := by
    have h1 : (jMap.app ⟨op V'⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V' ⟶ V')) from ⟨⟨𝟙 V'⟩⟩) =
        (show ULift.{u + 1} (Discrete (V' ⟶ U)) from ⟨⟨j⟩⟩) := by
      apply hpt_eq
      change 𝟙 V' ≫ j = j
      exact Category.id_comp j
    change (a.app ⟨op V'⟩).toFunctor.obj
      ((jMap.app ⟨op V'⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V' ⟶ V')) from ⟨⟨𝟙 V'⟩⟩)) = _
    rw [h1]
  exact ⟨V', j, a', hR.property_snd (𝟙 (yoneda.obj U)), hrep_transport (HoldsViaSome @Etale) ha,
    hrep_transport (HoldsViaSome @Surjective) hs, y.obj, y.property, ⟨eqToIso hy_eq⟩⟩

/-- In the trivialised-atlas situation: `VB` is a stack over `Spec k`, the closed substack
`Z₀` has no integral closed substacks of dimension `n + dimVa` (when `0 ≤ n + dimVa`) if an
étale atlas `eVB` of `VB` by the product scheme `U2 × Va` exists, `dim U2 ≤ dim B`, the
projection `VB → B` over the atlas pulls `Z₀` back outside the open `U2 × Ua`, and
`dim B - n < cod` for the complement codimension `cod` in `Va`. -/
theorem torsorOpenBundle_complement_no_cycles
    {k : Type u} [Field k]
    (B VB : StackOver (Spec (CommRingCat.of k))) (πB : StackOver.Hom VB B)
    (hB : IsSeparatedDMFiniteType B)
    (Z₀ : ClosedSubstack VB.X)
    {n : ℤ} {dimVa cod : ℕ} (hcodB : B.chowDimension - n < (cod : ℤ))
    (hd0 : 0 ≤ B.chowDimension)
    (Va Ua : Scheme.{u}) (πVa : Va ⟶ Spec (CommRingCat.of k)) (eps : Ua ⟶ Va)
    [IsOpenImmersion eps] [LocallyOfFiniteType πVa]
    (hcodpair : topologicalKrullDim ((Set.range eps.base)ᶜ : Set Va) +
      (cod : WithBot ℕ∞) ≤ (dimVa : WithBot ℕ∞))
    (U2 : Scheme.{u}) (s2 : U2 ⟶ Spec (CommRingCat.of k)) (hs2 : LocallyOfFiniteType s2)
    (hdimU2 : topologicalKrullDim U2 ≤ WithBot.some (Int.toNat B.chowDimension : ℕ∞))
    (eVB : StackInGroupoids.Hom (schemeStack (pullback s2 πVa)) VB.X)
    (heVB : IsRepresentableWith (HoldsViaSome @Etale) eVB)
    (hsVB : IsRepresentableWith (HoldsViaSome @Surjective) eVB)
    (hout : ∀ (T : Scheme.{u}) (t : T ⟶ pullback s2 πVa),
      Z₀.objects.prop ⟨op T⟩ ((eVB.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) →
      Set.range (t ≫ pullback.snd s2 πVa).base ⊆ (Set.range eps.base)ᶜ) :
    ∀ W : IntegralSubstack.IntegralClosedSubstack (Z₀.toStackOver VB),
      W.dimension = WithBot.some (Int.toNat (n + (dimVa : ℤ)) : ℕ∞) →
      ¬ 0 ≤ n + (dimVa : ℤ) := by
  intro W hW hk0
  obtain ⟨V0, j0, b0, hj0, hb0et, hb0surj, y, hy, ⟨hyiso⟩⟩ :=
    exists_closed_chart_point_iso VB Z₀ eVB heVB hsVB
  obtain ⟨V1, j1, b1, hj1, hb1, hs1, -⟩ :=
    closedSubstack_exists_closed_chart (Z₀.toStackOver VB) W.W b0 hb0et hb0surj
  have hdimV1 : W.dimension = topologicalKrullDim V1 := (W.dimension_eq_atlas V1 b1 hb1 hs1).symm
  haveI : (Z₀.objects.prop ⟨op V0⟩).IsClosedUnderIsomorphisms :=
    Z₀.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op V0⟩
  have hprop_e : Z₀.objects.prop ⟨op V0⟩
      ((eVB.app ⟨op V0⟩).toFunctor.obj ⟨⟨j0⟩⟩) :=
    (Z₀.objects.prop ⟨op V0⟩).prop_of_iso hyiso hy
  have hr : Set.range (j0 ≫ pullback.snd s2 πVa).base ⊆ (Set.range eps.base)ᶜ :=
    hout V0 j0 hprop_e
  have hV1ne : Nonempty V1 := by
    have hne : ¬ IsEmpty V1 := by
      rw [← Stacks.topologicalKrullDim_eq_bot_iff_isEmpty, ← hdimV1, hW]
      simp
    exact not_isEmpty_iff.mp hne
  obtain ⟨xV1⟩ := hV1ne
  haveI : Surjective s2 := ⟨fun pt =>
    ⟨(pullback.fst s2 πVa).base ((j0).base (j1.base xV1)), Subsingleton.elim _ _⟩⟩
  haveI : Flat s2 := Stacks.KunnethLowDegree.flat_of_spec_field s2
  haveI : LocallyOfFinitePresentation s2 := by
    infer_instance
  haveI : LocallyOfFiniteType (Over.mk πVa).hom := inferInstanceAs (LocallyOfFiniteType πVa)
  obtain ⟨Zsch, ιZ, hι, hrange, hempty, hrel⟩ := exists_closedSubscheme_relativeDimensionLE
    (Over.mk πVa) eps hcodpair s2 s2 πVa (pullback.snd s2 πVa)
    (IsPullback.of_hasPullback s2 πVa).flip (Set.range eps.base)ᶜ rfl
  haveI : AlgebraicGeometry.IsClosedImmersion ιZ := hι
  haveI hrel' : RelativeDimensionLE (dimVa - cod) (ιZ ≫ πVa) := hrel
  have hmem : ∀ x : V1, ((j1 ≫ j0).base x) ∈
      (pullback.snd s2 πVa).base ⁻¹' (Set.range eps.base)ᶜ := by
    intro x
    have h := hr ⟨j1.base x, rfl⟩
    simpa [Scheme.Hom.comp_apply] using h
  have hWle : W.dimension ≤ topologicalKrullDim
      ((pullback.snd s2 πVa).base ⁻¹' Set.range ιZ.base : Set _) := by
    haveI : AlgebraicGeometry.IsClosedImmersion j1 := hj1
    haveI : AlgebraicGeometry.IsClosedImmersion j0 := hj0
    haveI : AlgebraicGeometry.IsClosedImmersion (j1 ≫ j0) :=
      AlgebraicGeometry.IsClosedImmersion.comp j1 j0
    have hemb : Topology.IsEmbedding (j1 ≫ j0).base :=
      (j1 ≫ j0).isClosedEmbedding.isEmbedding
    rw [hdimV1, hrange]
    exact (hemb.codRestrict _ hmem).isInducing.topologicalKrullDim_le
  by_cases hc : cod ≤ dimVa
  · haveI : LocallyOfFiniteType (ιZ ≫ πVa) := inferInstance
    exact complement_dimension_false_det hd0 hW
      (hWle.trans (krullDim_preimage_snd_le s2 hs2 s2 πVa ιZ (dimVa - cod))) hdimU2 hc hcodB hk0
  · have hZe : IsEmpty Zsch := hempty (not_le.mp hc)
    have he : IsEmpty ((pullback.snd s2 πVa).base ⁻¹' Set.range ιZ.base : Set _) :=
      ⟨fun x => hZe.false x.2.choose⟩
    rw [(Stacks.topologicalKrullDim_eq_bot_iff_isEmpty _).mpr he, le_bot_iff, hW] at hWle
    exact WithBot.coe_ne_bot hWle

end HodgeAtoms.Stack
