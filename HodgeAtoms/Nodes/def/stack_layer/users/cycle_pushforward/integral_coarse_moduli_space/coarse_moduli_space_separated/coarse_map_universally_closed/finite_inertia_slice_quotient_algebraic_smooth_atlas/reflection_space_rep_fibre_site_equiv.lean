module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.homLift_id_equiv.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.ElementsSpan
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

/-!
# Fibre extraction at one scheme of a fixed big site

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_equiv_normalized`:
for one fixed big fppf site `B'` and one scheme `V` of `B'`, an equivalence over `B'` between
the 2-fibre product over `B'` (formed with a point `y'` agreeing on objects with the canonical
point of `tcal`) and the category of elements of a presheaf `P` isomorphic to the restriction of
`F`, evaluated at the site object of `x ∈ F(V)` over `q(x)`, gives a functor from the discrete
category on `F(V)` to the categorical pullback of `p` and `t` over `V` which is an equivalence
and lies over `q`. Its first component is heterogeneously the presentation fibre of
`E.inv`. Its inverse isomorphism, postcomposed with the inverse identity constraint of `W0`
at that first component, is heterogeneously the fibre component of the comparison: the raw
fibre lands in the identity-reindexing of the target, and the pseudofunctor unit `mapId`
carries it to the target itself. `𝒳.X = W0` aligns the two legs by substitution.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

open StacksBridge

/-- Read a section off a vertical comparison. Fixing the first leg lets us use
the section of the first projection directly, with the second leg discrete. -/
private theorem sectionsOfDiscreteLeg
    {C X Y S : Type (u + 1)} [Category.{u} C] [Category.{u} X] [Category.{u} Y] [Category.{u} S]
    {uX : X ⥤ C} {uY : Y ⥤ C} {uS : S ⥤ C} {L : X ⥤ S} {R : Y ⥤ S}
    {P : Xᵒᵖ ⥤ Type u}
    (E : Stacks.StacksRepresentableCFG.EquivalenceOver (Stacks.CategoryTheory.TwoFibreProductOver.fst uX uY uS L R)
      (Stacks.CategoryTheory.presheafOfCategories (P ⋙ typeToCat)).p)
    (hS : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids uS)) (w : X)
    {I : Type*} (Y' : I → Y) (hy : ∀ i, uY.obj (Y' i) = uX.obj w)
    (cover : ∀ y, uY.obj y = uX.obj w → ∃ i, Y' i = y)
    (disc : ∀ i j (f : Y' i ⟶ Y' j), uY.IsHomLift (𝟙 (uX.obj w)) f →
      ∃ h : i = j, f = eqToHom (congrArg Y' h))
    (D : I → Type*)
    (lift : ∀ i, D i ≃ {f : L.obj w ⟶ R.obj (Y' i) // uS.IsHomLift (𝟙 (uX.obj w)) f})
    (Q : (Σ i, D i) → Stacks.CategoryTheory.TwoFibreProductOver uX uY uS L R → Prop)
    (hq : ∀ i (d : D i) (e : L.obj w ≅ R.obj (Y' i))
      (he : uS.IsHomLift (𝟙 (uX.obj w)) e.hom), e.hom = (lift i d).val →
      Q ⟨i, d⟩ ⟨_, w, Y' i, rfl, hy i, e, he⟩) :
    ∃ b : (Σ i, D i) ≃ P.obj (op w),
      ∀ z, Q z (E.inv.functor.obj ⟨w, Discrete.mk (b z)⟩) := by
  let A : (Σ i, D i) → Stacks.CategoryTheory.TwoFibreProductOver uX uY uS L R := fun z =>
    let f := lift z.1 z.2
    have : IsIso f.val :=
      Stacks.CategoryTheory.Functor.isIso_of_fiber_isGroupoid (hS.fiber_isGroupoid _) f.val f.property
    ⟨_, w, Y' z.1, rfl, hy z.1, asIso f.val, f.property⟩
  let sec (z : Σ i, D i) := Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj E (A z) (W := w) rfl
  have inj : Function.Injective sec := by
    rintro ⟨i, d⟩ ⟨j, d'⟩ h
    let m := (Stacks.CategoryTheory.PresheafOfCategories.fiberIsoOfSectionOfObj_eq E
      (z := A ⟨i, d⟩) (z' := A ⟨j, d'⟩) (W := w) rfl rfl h).hom
    let f : A ⟨i,d⟩ ⟶ A ⟨j,d'⟩ := m.val
    have hv : (Stacks.CategoryTheory.TwoFibreProductOver.fst uX uY uS L R).IsHomLift (𝟙 w) f := m.property
    have hb := Stacks.CategoryTheory.TwoFibreProductOver.isHomLift_b_of_isHomLift_fst (𝟙 w) f hv
    rw [uX.map_id] at hb
    obtain ⟨rfl, hb'⟩ := disc i j f.b hb
    have ha : f.a = 𝟙 w := by
      have hfac := IsHomLift.fac' (Stacks.CategoryTheory.TwoFibreProductOver.fst uX uY uS L R) (𝟙 w) f
      change f.a = eqToHom (rfl : w = w) ≫ 𝟙 w ≫ eqToHom rfl at hfac
      simpa using hfac
    have hw : L.map f.a ≫ (lift i d').val = (lift i d).val ≫ R.map f.b := f.w
    rw [ha, hb', eqToHom_refl, L.map_id, R.map_id, Category.id_comp, Category.comp_id] at hw
    obtain rfl := (lift i).injective (Subtype.ext hw)
    rfl
  have normal (s : P.obj (op w)) : ∃ z, A z = E.inv.functor.obj ⟨w, Discrete.mk s⟩ := by
    have hx : (E.inv.functor.obj ⟨w, Discrete.mk s⟩).x = w :=
      Functor.congr_obj E.inv.w _
    generalize E.inv.functor.obj ⟨w, Discrete.mk s⟩ = a at hx ⊢
    obtain ⟨b, x, y, hxb, hyb, e, he⟩ := a
    change x = w at hx
    subst x
    subst hxb
    obtain ⟨i, rfl⟩ := cover y hyb
    obtain ⟨d, hd⟩ := (lift i).surjective ⟨e.hom, he⟩
    refine ⟨⟨i,d⟩, ?_⟩
    have hi : (A ⟨i,d⟩).iso = e := Iso.ext (congrArg Subtype.val hd)
    exact congrArg (fun k : {k : L.obj w ≅ R.obj (Y' i) //
        uS.IsHomLift (𝟙 (uX.obj w)) k.hom} =>
      (⟨_, w, Y' i, rfl, hy i, k.val, k.property⟩ : Stacks.CategoryTheory.TwoFibreProductOver uX uY uS L R))
      (show (⟨(A ⟨i,d⟩).iso, (A ⟨i,d⟩).vertical⟩ : {k : L.obj w ≅ R.obj (Y' i) //
        uS.IsHomLift (𝟙 (uX.obj w)) k.hom}) = ⟨e, he⟩ from Subtype.ext hi)
  have recover (s : P.obj (op w)) : ∃ z, sec z = s ∧ A z = E.inv.functor.obj ⟨w, Discrete.mk s⟩ := by
    obtain ⟨z, hz⟩ := normal s
    refine ⟨z, ?_, hz⟩
    have h := Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj_inv_obj E ⟨w, Discrete.mk s⟩
    exact (congrArg (fun a : (Stacks.CategoryTheory.TwoFibreProductOver.fst uX uY uS L R).Fiber w =>
      Stacks.CategoryTheory.PresheafOfCategories.sectionOfObj E a.val a.property)
      (show (⟨A z, rfl⟩ : (Stacks.CategoryTheory.TwoFibreProductOver.fst uX uY uS L R).Fiber w) =
        ⟨E.inv.functor.obj ⟨w, Discrete.mk s⟩, Functor.congr_obj E.inv.w _⟩ from
          Subtype.ext hz)).trans h
  refine ⟨Equiv.ofBijective sec ⟨inj, fun s => (recover s).imp fun _ h => h.1⟩, ?_⟩
  intro z
  obtain ⟨z', hs, hz⟩ := recover (sec z)
  obtain rfl := inj hs
  change Q z' (E.inv.functor.obj ⟨w, Discrete.mk (sec z')⟩)
  rw [← hz]
  exact hq z'.1 z'.2 (A z').iso (A z').vertical rfl

/-- Fixed-site fibre extraction: an equivalence over one big site, evaluated at the site
object of a point of `F` over a scheme of that site, is an equivalence from the discrete
category on that fibre of `F` to the categorical pullback of `p` and `t`, lying over `q`,
with components given by the inverse functor of the equivalence. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_site_equiv"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibreSiteEquiv
    (W0 : StackInGroupoids.{u}) (Ua : Scheme.{u})
    (p : (schemeStack Ua).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (𝒳 : StackOver (⊤_ Scheme.{u})) (h𝒳 : 𝒳.X = W0)
    (pOver : StackOver.Hom (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (hlink : HEq pOver.left p)
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB' : B'.Contains (⊤_ Scheme.{u}))
    (T : Scheme.{u}) (hT' : B'.Contains T)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (t𝒳 : (schemeStack T).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (ht𝒳eq : HEq t𝒳 t)
    (ht𝒳 : ∀ (S : Scheme.{u}) (h : S ⟶ T),
      𝒳.str ((t𝒳.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨h⟩⟩)) =
        h ≫ Limits.terminal.from T)
    (y' : Over (Over.left (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T))) ⥤
      (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.obj)
    (hy' : y' ⋙ (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p =
      Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT' (Limits.terminal.from T)).hom)
    (hylink' : ∀ W, (StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).obj
        (y'.obj W) =
      (StacksBridge.mrPointFunctor B' (⊤_ Scheme.{u}) hSB' 𝒳 hT'
        (Limits.terminal.from T) t𝒳 ht𝒳).obj W)
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T)
    (P : (Stacks.AlgebraicGeometry.BigFppfOver B' T hT')ᵒᵖ ⥤ Type u)
    (hisoP : (StacksBridge.spaceRestriction B' T hT' F q).toFunctor ≅ P)
    (E : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map (Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hT'
          (Limits.terminal.from T)).hom)
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB'
          (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
        (StacksBridge.toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳).val.p
        y'
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)))
      (Stacks.CategoryTheory.presheafOfCategories (P ⋙ typeToCat)).p)
    (V : Scheme.{u}) (hV : B'.Contains V) :
    ∃ e : (Pseudofunctor.ofPresheaf F).obj ⟨op V⟩ ⥤
        CategoricalPullback (p.app ⟨op V⟩).toFunctor (t.app ⟨op V⟩).toFunctor,
      e.IsEquivalence ∧
      (∀ x : F.obj (op V),
        (e.obj (show ULift.{u + 1} (Discrete (F.obj (op V))) from ⟨⟨x⟩⟩)).snd =
          (show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨q.app (op V) x⟩⟩)) ∧
      ∀ x : F.obj (op V),
        HEq (e.obj (show ULift.{u + 1} (Discrete (F.obj (op V))) from ⟨⟨x⟩⟩)).fst
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB'
              (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).obj
            (E.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hV (q.app (op V) x),
              Discrete.mk (hisoP.hom.app (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hV (q.app (op V) x)))
                ⟨x, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                  (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hV (q.app (op V) x))) x).2 rfl⟩)⟩).y).fiber ∧
        HEq
          ((StacksBridge.toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳).map
            (E.inv.functor.obj ⟨Stacks.AlgebraicGeometry.siteObject B' T hT' hV (q.app (op V) x),
              Discrete.mk (hisoP.hom.app (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hV (q.app (op V) x)))
                ⟨x, (StacksBridge.mem_spaceRestriction_iff B' T hT' F q
                  (op (Stacks.AlgebraicGeometry.siteObject B' T hT' hV (q.app (op V) x))) x).2 rfl⟩)⟩).iso.hom).fiber
          ((e.obj (show ULift.{u + 1} (Discrete (F.obj (op V))) from ⟨⟨x⟩⟩)).iso.inv ≫
            (Cat.Hom.toNatIso
              (W0.toSchPseudofunctor.mapId (.mk (op V)))).inv.app
              ((p.app ⟨op V⟩).toFunctor.obj
                (e.obj (show ULift.{u + 1} (Discrete (F.obj (op V))) from ⟨⟨x⟩⟩)).fst)) := by
  subst h𝒳
  have hp : pOver.left = p := eq_of_heq hlink
  have ht : t𝒳 = t := eq_of_heq ht𝒳eq
  subst p t
  let U := schemeOverStack (Over.mk (Limits.terminal.from Ua))
  let I := ((schemeStack Ua).toSchPseudofunctor.obj ⟨op V⟩ : Type (u + 1))
  let pV : (schemeStack Ua).toSchPseudofunctor.obj ⟨op V⟩ ⥤
      𝒳.X.toSchPseudofunctor.obj ⟨op V⟩ := (pOver.left.app ⟨op V⟩).toFunctor
  let tV := (t𝒳.app ⟨op V⟩).toFunctor
  let W (g : V ⟶ T) := Stacks.AlgebraicGeometry.siteObject B' T hT' hV g
  let base (g : V ⟶ T) := Stacks.AlgebraicGeometry.siteObject B' (⊤_ Scheme.{u}) hSB' hV
    (g ≫ Limits.terminal.from T)
  let D (g : V ⟶ T) (a : I) := tV.obj ⟨⟨g⟩⟩ ⟶ pV.obj a
  let Y := toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' U
  let S := toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒳
  let Yread := toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' U
  let Sread := toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒳
  let G := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
    (toCatFiberedInGroupoidsMap B' (⊤_ Scheme.{u}) hSB' pOver)
  let unit := Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V)))
  have hI : CategoryTheory.IsDiscrete ((schemeStack Ua).toSchPseudofunctor.obj ⟨op V⟩) :=
    TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
  have htV : CategoryTheory.IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨op V⟩) :=
    TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
  have point (g : V ⟶ T) :
      ∃ b : (Σ a, D g a) ≃ P.obj (op (W g)), ∀ z,
        HEq z.1 (Yread.obj (E.inv.functor.obj ⟨W g, Discrete.mk (b z)⟩).y).fiber ∧
        HEq (Sread.map (E.inv.functor.obj ⟨W g, Discrete.mk (b z)⟩).iso.hom).fiber
          (z.2 ≫ unit.inv.app (pV.obj z.1)) := by
    have str (a : I) : U.str a = (base g).hom.hom := Subsingleton.elim _ _
    let raw (a : I) : ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' U := ⟨⟨base g, a⟩, str a⟩
    let Y' (a : I) := toCatFiberedInGroupoidsObj B' (⊤_ Scheme.{u}) hSB' (raw a)
    have hy (a : I) : Y.val.p.obj (Y' a) = base g :=
      toCatFiberedInGroupoids_p_obj _ _ _ (raw a)
    have cover (y : Y.val.obj) (h : Y.val.p.obj y = base g) : ∃ a, Y' a = y := by
      have hb := (toCatFiberedInGroupoids_p_obj_toObj B' (⊤_ Scheme.{u}) hSB' y).symm.trans h
      have hr : ∃ a, raw a = Yread.obj y := by
        change (Yread.obj y).base = base g at hb
        generalize Yread.obj y = o at hb ⊢
        obtain ⟨⟨b, f⟩, hs⟩ := o
        change b = base g at hb
        subst b
        exact ⟨f, rfl⟩
      obtain ⟨a, ha⟩ := hr
      exact ⟨a, (congrArg (toCatFiberedInGroupoidsObj B' _ hSB') ha).trans
        (toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj _ _ _ y)⟩
    have disc (i j : I) (f : Y' i ⟶ Y' j) (hf : Y.val.p.IsHomLift (𝟙 (base g)) f) :
        ∃ h : i = j, f = eqToHom (congrArg Y' h) := by
      obtain ⟨l, -⟩ := toCatFiberedInGroupoids_homLift_id_equiv B' _ hSB'
        (𝒳 := U) (T := base g) i j (str i) (str j)
      have hij : i = j := IsDiscrete.eq_of_hom (l.symm ⟨f, hf⟩)
      subst j
      have hid : Y.val.p.IsHomLift (𝟙 (base g)) (𝟙 (Y' i)) := by
        rw [← hy i]
        infer_instance
      exact ⟨rfl, congrArg Subtype.val (l.symm.injective
        (show l.symm ⟨f, hf⟩ = l.symm ⟨𝟙 (Y' i), hid⟩ from
          @Subsingleton.elim _ (hI.subsingleton i i) _ _))⟩
    have lifts (i : I) :
        ∃ l : D g i ≃ {f : y'.obj (W g) ⟶ G.obj (Y' i) //
          S.val.p.IsHomLift (𝟙 (base g)) f}, ∀ d,
          HEq (Sread.map (l d).val).fiber (d ≫ unit.inv.app (pV.obj i)) := by
      let s : ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 :=
        ⟨⟨base g, tV.obj ⟨⟨g⟩⟩⟩, ht𝒳 V g⟩
      let r : ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒳 :=
        ⟨⟨base g, pV.obj i⟩, (pOver.str_app V i).trans (str i)⟩
      have hs : y'.obj (W g) = toCatFiberedInGroupoidsObj B' _ hSB' s := by
        refine (toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj
          B' _ hSB' (y'.obj (W g))).symm.trans ?_
        apply congrArg (toCatFiberedInGroupoidsObj B' _ hSB')
        exact (hylink' (W g)).trans (mrPointFunctor_obj _ _ _ _ _ _ _ _ _)
      have hr : G.obj (Y' i) = toCatFiberedInGroupoidsObj B' _ hSB' r := by
        refine (homFunctor_toCatFiberedInGroupoidsMap_obj B' _ hSB' pOver (Y' i)).trans ?_
        apply congrArg (toCatFiberedInGroupoidsObj B' _ hSB')
        dsimp only [Y']
        rw [toCatFiberedInGroupoidsToObj_obj, toBigFppfFunctor_obj]
        rfl
      rw [hs, hr]
      obtain ⟨l, hl, -⟩ := toCatFiberedInGroupoids_homLift_id_equiv B' _ hSB'
        (𝒳 := 𝒳) (T := base g) s.fiber r.fiber s.str_eq r.str_eq
      refine ⟨l, fun d => ?_⟩
      rw [hl d]
      exact toCatFiberedInGroupoidsToObj_map_fiber_heq B' _ hSB' (a := s) (b := r) _
    choose lift hlift using lifts
    refine sectionsOfDiscreteLeg E S.property (W g) Y' hy cover disc (D g) lift
      (fun z A => HEq z.1 (Yread.obj A.y).fiber ∧
        HEq (Sread.map A.iso.hom).fiber (z.2 ≫ unit.inv.app (pV.obj z.1))) ?_
    intro i d e he h
    refine ⟨(toCatFiberedInGroupoidsToObj_obj_fiber_heq B' _ hSB' (raw i)).symm, ?_⟩
    change HEq (Sread.map e.hom).fiber _
    rw [h]
    exact hlift i d
  choose b hb using point
  -- Partition F(V) by q, identify each part with P over the corresponding
  -- site object, and then use the inverse of the section map.
  let qV : F.obj (op V) → (V ⟶ T) := fun x => q.app (op V) x
  let part (g : V ⟶ T) : {x // qV x = g} ≃ P.obj (op (W g)) :=
    (show {x // qV x = g} ≃ (spaceRestriction B' T hT' F q).toFunctor.obj (op (W g)) from
      { toFun x := ⟨x.val, (mem_spaceRestriction_iff B' T hT' F q (op (W g)) x.val).2 x.property⟩
        invFun x := ⟨x.val, (mem_spaceRestriction_iff B' T hT' F q (op (W g)) x.val).1 x.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }).trans (hisoP.app (op (W g))).toEquiv
  let dataEquiv : F.obj (op V) ≃ Σ g, Σ a, D g a :=
    (Equiv.sigmaFiberEquiv qV).symm.trans
      (Equiv.sigmaCongrRight fun g => (part g).trans (b g).symm)
  let pack : (Σ g, Σ a, D g a) ≃ CategoricalPullback pV tV :=
    { toFun z := by
        have : IsIso z.2.2 := IsGroupoid.all_isIso _
        exact ⟨z.2.1, ⟨⟨z.1⟩⟩, (asIso z.2.2).symm⟩
      invFun z := ⟨z.snd.down.as, z.fst, z.iso.inv⟩
      left_inv _ := rfl
      right_inv := by
        rintro ⟨a, ⟨⟨g⟩⟩, i⟩
        have : IsIso i.inv := IsGroupoid.all_isIso _
        have hi : (asIso i.inv).symm = i :=
          congrArg Iso.symm (show asIso i.inv = i.symm from Iso.ext rfl)
        exact congrArg (fun k => (⟨a, ⟨⟨g⟩⟩, k⟩ : CategoricalPullback pV tV)) hi }
  let objOf := dataEquiv.trans pack
  let e : (Pseudofunctor.ofPresheaf F).obj ⟨op V⟩ ⥤ CategoricalPullback pV tV :=
    { obj x := objOf x.down.as
      map {x y} f := eqToHom (congrArg objOf
        ((Pseudofunctor.nonempty_hom_ofPresheaf_obj_iff (P := F) x y).1 ⟨f⟩))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  have full : e.Full := by
    refine ⟨fun {x y} f => ?_⟩
    have h : x.down.as = y.down.as := objOf.injective (IsDiscrete.eq_of_hom f)
    have hxy : x = y := ULift.ext (Discrete.ext h)
    exact ⟨eqToHom hxy, Subsingleton.elim _ _⟩
  have ess : e.EssSurj := by
    refine ⟨fun z => ⟨⟨⟨objOf.symm z⟩⟩, ⟨eqToIso (objOf.apply_symm_apply z)⟩⟩⟩
  refine ⟨e, ⟨⟨fun {_ _} f g _ => Subsingleton.elim f g⟩, full, ess⟩, fun _ => rfl, ?_⟩
  intro x
  let s := part (qV x) ⟨x, rfl⟩
  have h := hb (qV x) ((b (qV x)).symm s)
  rw [Equiv.apply_symm_apply] at h
  exact h

end HodgeAtoms.Stack
