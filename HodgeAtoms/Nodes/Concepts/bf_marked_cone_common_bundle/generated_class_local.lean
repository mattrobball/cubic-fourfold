module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.quotient_site_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

/-!
# Classes of locally generated points are locally restrictions of classes of generators

If a point is covered by maps from points with a property, then its class is, on a covering sieve, the
restriction of classes of points with the property.
-/

public section

set_option autoImplicit false

universe w t

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- If an object is covered by maps from objects with a property, then its class is, on a covering
sieve, the restriction of classes of objects with the property. -/
theorem local_class_of_local_prop {B X N D : Type*} [Category* B] [Category* X] [Category* N]
    [Category* D] {rX : X ⥤ B} {rN : N ⥤ B} {q : D ⥤ B} {pt : X ⥤ D} [pt.IsEquivalence]
    {n : N ⥤ D} (κ : pt ⋙ q ≅ rX) (ν : n ⋙ q ≅ rN) (J : GrothendieckTopology B)
    (hX : ∀ {y z x : X} (f : y ⟶ x) (h : z ⟶ x) (r : rX.obj y ⟶ rX.obj z),
      r ≫ rX.map h = rX.map f → ∃ g : y ⟶ z, g ≫ h = f)
    (G : Dᵒᵖ ⥤ AddCommGrpCat.{w}) (cl : ∀ a, G.obj (op (n.obj a)))
    (hcl : ∀ {a b : N} (m : a ⟶ b), cl a = G.map (n.map m).op (cl b)) (P : N → Prop)
    {x : X} {s : G.obj (op (pt.obj x))} {a : N} (ρ : n.obj a ≅ pt.obj x)
    (ha : cl a = G.map ρ.hom.op s) {V : Sieve (rN.obj a)} (hV : V ∈ J (rN.obj a))
    (hgen : ∀ (T : B) (t : T ⟶ rN.obj a), V t →
      ∃ (b : N) (m : b ⟶ a) (e : T ⟶ rN.obj b), e ≫ rN.map m = t ∧ P b) :
    ∃ U : Sieve (rX.obj x), U ∈ J (rX.obj x) ∧ ∀ (y : X) (f : y ⟶ x), U (rX.map f) →
      ∃ (z : X) (g : y ⟶ z) (s' : G.obj (op (pt.obj z))),
        (∃ (b : N) (ρ : n.obj b ≅ pt.obj z), P b ∧ cl b = G.map ρ.hom.op s') ∧
        G.map (pt.map g).op s' = G.map (pt.map f).op s := by
  let ψ : rN.obj a ⟶ rX.obj x := ν.inv.app a ≫ q.map ρ.hom ≫ κ.hom.app x
  let φ : rX.obj x ⟶ rN.obj a := κ.inv.app x ≫ q.map ρ.inv ≫ ν.hom.app a
  have hν : ∀ b, ν.hom.app b ≫ ν.inv.app b = 𝟙 _ := fun b => ν.hom_inv_id_app b
  have hν' : ∀ b, ν.inv.app b ≫ ν.hom.app b = 𝟙 _ := fun b => ν.inv_hom_id_app b
  have hκ : ∀ b, κ.hom.app b ≫ κ.inv.app b = 𝟙 _ := fun b => κ.hom_inv_id_app b
  have hκ' : ∀ b, κ.inv.app b ≫ κ.hom.app b = 𝟙 _ := fun b => κ.inv_hom_id_app b
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    have h : φ ≫ ψ = κ.inv.app x ≫ (q.map ρ.inv ≫ (ν.hom.app a ≫ ν.inv.app a) ≫ q.map ρ.hom) ≫
        κ.hom.app x := by simp only [φ, ψ, Category.assoc]
    rw [h, hν]
    refine Eq.trans ?_ (hκ' x)
    refine congrArg (κ.inv.app x ≫ ·) (Eq.trans (congrArg (· ≫ κ.hom.app x) ?_)
      (Category.id_comp _))
    refine (congrArg (q.map ρ.inv ≫ ·) (Category.id_comp _)).trans ?_
    rw [← q.map_comp, ρ.inv_hom_id, q.map_id]
    rfl
  refine ⟨V.pullback φ, J.pullback_stable φ hV, fun y f hf => ?_⟩
  obtain ⟨b, m, e, he, hb⟩ := hgen _ (rX.map f ≫ φ) hf
  let z := pt.objPreimage (n.obj b)
  let j : pt.obj z ≅ n.obj b := pt.objObjPreimageIso (n.obj b)
  let h : z ⟶ x := pt.preimage (j.hom ≫ n.map m ≫ ρ.hom)
  have hh : pt.map h = j.hom ≫ n.map m ≫ ρ.hom := pt.map_preimage _
  have h₁ : q.map (pt.map h) ≫ κ.hom.app x = κ.hom.app z ≫ rX.map h := κ.hom.naturality h
  have h₂ : q.map (n.map m) ≫ ν.hom.app a = ν.hom.app b ≫ rN.map m := ν.hom.naturality m
  have h₂' : q.map (n.map m) = ν.hom.app b ≫ rN.map m ≫ ν.inv.app a := by
    rw [← Category.assoc, ← h₂, Category.assoc, hν]
    exact (Category.comp_id _).symm
  let u : rN.obj b ⟶ rX.obj z := ν.inv.app b ≫ q.map j.inv ≫ κ.hom.app z
  have hu : u ≫ rX.map h = rN.map m ≫ ψ := by
    have e₁ : u ≫ rX.map h = ν.inv.app b ≫ q.map (j.inv ≫ pt.map h) ≫ κ.hom.app x := by
      simp only [u, Category.assoc, q.map_comp, ← h₁]
    rw [e₁, hh, Iso.inv_hom_id_assoc, q.map_comp, h₂', Category.assoc, Category.assoc,
      Category.assoc, ← Category.assoc (ν.inv.app b), hν']
    exact Category.id_comp _
  obtain ⟨g, hg⟩ := hX f h (e ≫ u) (by
    rw [Category.assoc, hu, ← Category.assoc, he, Category.assoc, hφψ, Category.comp_id])
  refine ⟨z, g, G.map (pt.map h).op s, ⟨b, j.symm, hb, ?_⟩, ?_⟩
  · refine (hcl m).trans ((congrArg (G.map _) ha).trans ((abPresheaf_map_map G _ _ s).trans
      (Eq.trans ?_ (abPresheaf_map_map G _ _ s).symm)))
    refine congrArg (fun r : n.obj b ⟶ pt.obj x => G.map r.op s) ?_
    rw [hh]
    exact (Iso.inv_hom_id_assoc j _).symm
  · refine (abPresheaf_map_map G _ _ s).trans ?_
    rw [← pt.map_comp, hg]

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
  [HasSheafify J AddCommGrpCat.{1}]
  [∀ U, HasWeakSheafify (J.over U) (Type 1)] [∀ U, (J.over U).WEqualsLocallyBijective (Type 1)]
  [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "pt(" g ")" => Pseudofunctor.CoGrothendieck.map g ⋙
  sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)

/-- Let the total category of a stack `N` be equivalent to that of a derived Picard stack of `P`, over
the points of `F`, and let `G` be a presheaf identified with the first homology of `P`. If a point `a` of
`N` is covered in the flat topology by maps from points with the property `Q`, then a section of `G` which
is the class of `a` is, on a flat covering sieve, a restriction of classes of points with the property
`Q`. -/
theorem picardPointClass_local_of_generated (P : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat}
    (hPic : IsPicardStackOf P Pic) {X N : StackInGroupoids.{0}}
    (g : X.toSchPseudofunctor ⟶ sliceExtension F)
    (hg : (Pseudofunctor.CoGrothendieck.map g).IsEquivalence)
    (p : N.toSchPseudofunctor ⟶ sliceExtension F)
    (M : N.toSchPseudofunctor.CoGrothendieck ≌ Pic.CoGrothendieck)
    (hM : Nonempty (M.functor ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map p ⋙ sliceExtensionTotalComparison F))
    {G : (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ AddCommGrpCat.{1}}
    (e : G ≅ ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj)
    (Q : N.toSchPseudofunctor.CoGrothendieck → Prop)
    (x : X.toSchPseudofunctor.CoGrothendieck) (s : G.obj (op ((pt(g)).obj x)))
    (a : N.toSchPseudofunctor.CoGrothendieck) (ρ : (M.functor.obj a).base ≅ (pt(g)).obj x)
    (ha : picardPointClass P hPic (M.functor.obj a) =
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op
        (e.hom.app (op ((pt(g)).obj x)) s))
    (hgen : ∃ V : Sieve a.base, V ∈ Scheme.fppfTopology a.base ∧
      ∀ (T : Scheme.{0}) (f : T ⟶ a.base), V f →
        ∃ (b : N.toSchPseudofunctor.CoGrothendieck) (m : b ⟶ a) (u : T ⟶ b.base),
          u ≫ m.base = f ∧ Q b) :
    ∃ U : Sieve x.base, U ∈ Scheme.fppfTopology x.base ∧
      ∀ (y : X.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ x), U f.base →
        ∃ (z : X.toSchPseudofunctor.CoGrothendieck) (h : y ⟶ z)
          (s' : G.obj (op ((pt(g)).obj z))),
          (∃ (b : N.toSchPseudofunctor.CoGrothendieck) (σ : (M.functor.obj b).base ≅ (pt(g)).obj z),
            Q b ∧ picardPointClass P hPic (M.functor.obj b) =
              ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map
                σ.hom.op (e.hom.app (op ((pt(g)).obj z)) s')) ∧
            G.map ((pt(g)).map h).op s' = G.map ((pt(g)).map f).op s := by
  obtain ⟨hM⟩ := hM
  obtain ⟨V, hV, hgen⟩ := hgen
  let H := (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P
  have : (pt(g)).IsEquivalence := pointsToBigFlat_isEquivalence F g hg
  let κ : pt(g) ⋙ AsSmall.down ⋙ totalProj F ≅
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor :=
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map g)
      (sliceExtensionTotalComparisonProjection F)
  let ν : (M.functor ⋙ Pseudofunctor.CoGrothendieck.forget Pic) ⋙ AsSmall.down ⋙ totalProj F ≅
      Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor :=
    Functor.isoWhiskerRight hM (totalProj F) ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map p)
        (sliceExtensionTotalComparisonProjection F)
  have hlift : ∀ {y z x : X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ x) (h : z ⟶ x)
      (r : y.base ⟶ z.base), r ≫ h.base = f.base → ∃ l : y ⟶ z, l ≫ h = f := by
    intro y z x f h r hr
    let q := Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor
    have h₁ : q.IsHomLift h.base h := IsHomLift.map q h
    have h₂ : q.IsHomLift (r ≫ h.base) f := by rw [hr]; exact IsHomLift.map q f
    have h₃ : q.IsStronglyCartesian h.base h :=
      CategoryTheory.Functor.IsFiberedInGroupoids.isStronglyCartesian _ _
    obtain ⟨l, ⟨-, hl⟩, -⟩ := @CategoryTheory.Functor.IsStronglyCartesian.universal_property'
      _ _ _ _ q _ _ z x h.base h h₃ y r f h₂
    exact ⟨l, hl⟩
  have hnat : ∀ {y z : X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ z)
      (s : G.obj (op ((pt(g)).obj z))), H.obj.map ((pt(g)).map f).op (e.hom.app _ s) =
        e.hom.app _ (G.map ((pt(g)).map f).op s) := fun f s =>
    (ConcreteCategory.congr_hom (e.hom.naturality ((pt(g)).map f).op) s).symm
  have hinv : ∀ (z) (v : H.obj.obj (op ((pt(g)).obj z))),
      e.hom.app (op ((pt(g)).obj z)) (e.inv.app (op ((pt(g)).obj z)) v) = v := fun z v =>
    ConcreteCategory.congr_hom (e.inv_hom_id_app (op ((pt(g)).obj z))) v
  have hinv' : ∀ (z) (v : G.obj (op ((pt(g)).obj z))),
      e.inv.app (op ((pt(g)).obj z)) (e.hom.app (op ((pt(g)).obj z)) v) = v := fun z v =>
    ConcreteCategory.congr_hom (e.hom_inv_id_app (op ((pt(g)).obj z))) v
  obtain ⟨U, hU, hloc⟩ := local_class_of_local_prop κ ν Scheme.fppfTopology hlift H.obj
    (fun b => picardPointClass P hPic (M.functor.obj b))
    (fun m => picardPointClass_of_hom P hPic (M.functor.map m)) Q ρ ha hV hgen
  refine ⟨U, hU, fun y f hf => ?_⟩
  obtain ⟨z, h, v, ⟨b, σ, hb, hσ⟩, hv⟩ := hloc y f hf
  refine ⟨z, h, e.inv.app _ v, ⟨b, σ, hb, hσ.trans (congrArg (H.obj.map σ.hom.op) (hinv z v).symm)⟩, ?_⟩
  have h₁ : e.hom.app (op ((pt(g)).obj y)) (G.map ((pt(g)).map h).op (e.inv.app _ v)) =
      e.hom.app (op ((pt(g)).obj y)) (G.map ((pt(g)).map f).op s) :=
    (hnat h _).symm.trans ((congrArg (H.obj.map ((pt(g)).map h).op) (hinv z v)).trans
      (hv.trans (hnat f s)))
  exact (hinv' y _).symm.trans ((congrArg (e.inv.app (op ((pt(g)).obj y))) h₁).trans (hinv' y _))

end HodgeAtoms.Stack
