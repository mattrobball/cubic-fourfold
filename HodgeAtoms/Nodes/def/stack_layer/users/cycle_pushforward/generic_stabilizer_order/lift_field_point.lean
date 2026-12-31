module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `φ : Y ⟶ Z` be a representable open immersion of stacks and `K` a field. An object `w` of
`Z` over `Spec K` whose point lies in the image of `|Y|` is isomorphic to the image of an object
of `Y` over `Spec K`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point"]
theorem representableOpenImmersion_lift_field_point {Y Z : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom Y Z)
    (hφ : representableOpenImmersion Z.toSchPseudofunctor Y.toSchPseudofunctor φ)
    (f : dmFiniteTypeProperStacks.points Y → dmFiniteTypeProperStacks.points Z)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme Y T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Z T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (K : Type u) [Field K] (w : Z.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (hw : (show dmFiniteTypeProperStacks.points Z from
      Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, w⟩) ∈ Set.range f) :
    ∃ x : Y.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩,
      Nonempty ((φ.app ⟨op (Spec (.of K))⟩).toFunctor.obj x ≅ w) := by
  obtain ⟨p, hp⟩ := hw
  obtain ⟨a, ha⟩ := StackPoints.exists_rep p
  subst ha
  obtain ⟨S, hS, y⟩ := a
  have hSfield : Subsingleton S ∧ Nonempty S := by
    obtain ⟨K₀, hK₀, ⟨e⟩⟩ := hS
    let _ := hK₀.toField
    let e : S ≅ Spec (CommRingCat.of K₀) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have hSsub : Subsingleton S := hSfield.1
  have hSnon : Nonempty S := hSfield.2
  have s₀ : S := Classical.choice hSnon
  let mkHom : ∀ (X : StackInGroupoids.{u}) (T : Scheme.{u}),
      X.toSchPseudofunctor.obj ⟨op T⟩ → StackInGroupoids.Hom (schemeStack T) X := by
    intro X T x₀
    let F := X.toSchPseudofunctor
    let discEq : ∀ {S : Scheme.{u}} {x y : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩}
        (_k : x ⟶ y), x = y := by
      intro S x y k
      have h := hom_eq (yoneda.obj T) k
      cases x with
      | up x =>
        cases y with
        | up y =>
          cases x; cases y
          exact congrArg (fun z => ULift.up (Discrete.mk z)) h
    let hmap2_eq : ∀ {d : LocallyDiscrete Scheme.{u}ᵒᵖ} {f₁ f₂ : ⟨op T⟩ ⟶ d}
        (α : f₁ ⟶ f₂),
        (F.map₂ α).toNatTrans.app x₀ = eqToHom (congrArg (fun k => (F.map k).toFunctor.obj x₀)
          (by cases f₁; cases f₂; exact congrArg _ (Discrete.eq_of_hom α))) := by
      intro d f₁ f₂ α
      have heq : f₁ = f₂ := by cases f₁; cases f₂; exact congrArg _ (Discrete.eq_of_hom α)
      subst heq
      have hα : α = 𝟙 f₁ := Subsingleton.elim _ _
      rw [hα, F.map₂_id]
      rfl
    let t : (schemeStack T).toSchPseudofunctor.StrongTrans F :=
        { app := fun b =>
          Cat.Hom.ofFunctor
            { obj := fun x => (F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj x₀
              map := fun {x y} k => eqToHom (by
                have hxy : x = y := discEq k
                subst hxy; rfl)
              map_id := fun _ => by simp
              map_comp := fun {x y z} f g => by simp }
          naturality := fun {a b} v =>
            Cat.Hom.isoMk
              (NatIso.ofComponents
                (fun x =>
                  (Cat.Hom.toNatIso (F.mapComp (pt (yoneda.obj T) x).op.toLoc v)).app x₀)
                (fun {x y} k => by
                  have hxy : x = y := discEq k
                  subst hxy
                  have hk : k = 𝟙 x := by cases k; rfl
                  subst hk
                  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))
          naturality_naturality := fun {a b} {v₁ v₂} η => by
            have hv : v₁ = v₂ := by
              cases v₁; cases v₂; exact congrArg _ (Discrete.eq_of_hom η)
            subst hv
            have hη : η = 𝟙 v₁ := Subsingleton.elim _ _
            rw [hη]
            simp
          naturality_id := fun a => by
            ext x
            change (F.mapComp (pt (yoneda.obj T) x).op.toLoc (𝟙 a)).hom.toNatTrans.app x₀ ≫
                (F.mapId a).hom.toNatTrans.app
                  ((F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj x₀) = _
            have h := F.mapComp_id_right_hom_app (pt (yoneda.obj T) x).op.toLoc x₀
            rw [h, Category.assoc]
            have hcancel : (F.mapId a).inv.toNatTrans.app
                  ((F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj x₀) ≫
                (F.mapId a).hom.toNatTrans.app
                  ((F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj x₀) = 𝟙 _ := by
              simp
            rw [hcancel]
            trans (F.map₂ (Bicategory.rightUnitor (pt (yoneda.obj T) x).op.toLoc).hom).toNatTrans.app x₀
            · exact Category.comp_id _
            · rw [hmap2_eq]
              simp
              rfl
          naturality_comp := fun {a b c} v₁ v₂ => by
            ext x
            have h := F.mapComp_assoc_right_hom_app (pt (yoneda.obj T) x).op.toLoc v₁ v₂ x₀
            rw [hmap2_eq] at h
            simp
            exact h }
    exact t
  have hofObj_iso : ∀ {W : StackInGroupoids.{u}} {T : Scheme.{u}}
      {x y : W.toSchPseudofunctor.obj (.mk (op T))}, Nonempty (x ≅ y) →
      ∀ s : T, StackPoints.ofObj x s = StackPoints.ofObj y s := by
    intro Z T x y ⟨e⟩ s
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Z.toSchPseudofunctor.map (𝟙 (Spec (T.residueField s))).op.toLoc).toFunctor.mapIso
      ((Z.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso e)
  have hofObj_map : ∀ {W : StackInGroupoids.{u}} {T' T : Scheme.{u}} (g : T' ⟶ T)
      (x : W.toSchPseudofunctor.obj (.mk (op T))) (s' : T'),
      StackPoints.ofObj ((W.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) s' =
        StackPoints.ofObj x (g s') := by
    intro Z T' T g x s'
    let L := Spec (T'.residueField s')
    let c₁ : L ⟶ T' := T'.fromSpecResidueField s'
    let c₂ : Spec (T.residueField (g s')) ⟶ T := T.fromSpecResidueField (g s')
    let j : L ⟶ Spec (T.residueField (g s')) := Spec.map (g.residueFieldMap s')
    have hcomm : c₁ ≫ g = j ≫ c₂ :=
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s').symm
    refine Quot.sound ⟨L, ⟨T'.residueField s', Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 L, j, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op L)))).app _ ≪≫
      ((Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp g.op.toLoc c₁.op.toLoc)).symm.app x) ≪≫
      eqToIso (congrArg (fun (u : L ⟶ T) =>
        (Z.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj x) hcomm) ≪≫
      (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapComp c₂.op.toLoc j.op.toLoc)).app x
  have hofObj_field : ∀ {W : StackInGroupoids.{u}} {T : Scheme.{u}} (hT : IsSpecOfField T)
      (x : W.toSchPseudofunctor.obj (.mk (op T))) (s : T),
      StackPoints.ofObj x s = Quot.mk _ ⟨T, hT, x⟩ := by
    intro Z T hT x s
    let L := Spec (T.residueField s)
    refine Quot.sound ⟨L, ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 L, T.fromSpecResidueField s, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId (.mk (op L)))).app _
  have hmkhom_iso : ∀ (X : StackInGroupoids.{u}) (T : Scheme.{u})
      (x₀ : X.toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (((mkHom X T x₀).app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅ x₀) := by
    intro X T x₀
    refine ⟨(Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op T⟩)).app x₀⟩
  have hpointY : dmFiniteTypeProperStacks.pointOfScheme Y S (mkHom Y S y) s₀ =
      StackPoints.mk ⟨S, hS, y⟩ := by
    change StackPoints.ofScheme (mkHom Y S y) s₀ = StackPoints.mk ⟨S, hS, y⟩
    rw [StackPoints.ofScheme_eq_ofObj]
    rw [hofObj_iso (hmkhom_iso Y S y) s₀]
    rw [hofObj_field hS y s₀]
    rw [StackPoints.mk_eq_quot_mk]
  have hpointZ : dmFiniteTypeProperStacks.pointOfScheme Z S
      (Pseudofunctor.StrongTrans.vcomp (mkHom Y S y) φ) s₀ =
      StackPoints.mk ⟨S, hS, (φ.app ⟨op S⟩).toFunctor.obj y⟩ := by
    change StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp (mkHom Y S y) φ) s₀ =
      StackPoints.mk ⟨S, hS, (φ.app ⟨op S⟩).toFunctor.obj y⟩
    rw [StackPoints.ofScheme_eq_ofObj]
    have hiso : Nonempty ((((Pseudofunctor.StrongTrans.vcomp (mkHom Y S y) φ).app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) ≅
        (φ.app ⟨op S⟩).toFunctor.obj y) := by
      obtain ⟨e⟩ := hmkhom_iso Y S y
      exact ⟨(φ.app ⟨op S⟩).toFunctor.mapIso e⟩
    rw [hofObj_iso hiso s₀]
    rw [hofObj_field hS ((φ.app ⟨op S⟩).toFunctor.obj y) s₀]
    rw [StackPoints.mk_eq_quot_mk]
  have hfp : f (StackPoints.mk ⟨S, hS, y⟩) = StackPoints.mk ⟨S, hS,
      (φ.app ⟨op S⟩).toFunctor.obj y⟩ := by
    rw [← hpointY, ← hpointZ]
    exact hf S (mkHom Y S y) s₀
  have hfeq : f (StackPoints.mk ⟨S, hS, y⟩) =
      StackPoints.mk ⟨Spec (.of K),
        ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, w⟩ := by
    rw [StackPoints.mk_eq_quot_mk ⟨Spec (.of K),
      ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, w⟩]
    exact hp
  have hpt_eq : StackPoints.mk ⟨Spec (.of K),
        ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, w⟩ =
      StackPoints.mk ⟨S, hS, (φ.app ⟨op S⟩).toFunctor.obj y⟩ :=
    hfeq.symm.trans hfp
  let Lifts : ∀ (T : Scheme.{u}), Z.toSchPseudofunctor.obj ⟨op T⟩ → Prop :=
    fun T z => ∃ y₀ : Y.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty ((φ.app ⟨op T⟩).toFunctor.obj y₀ ≅ z)
  have hspec : ∀ {T : Scheme.{u}} (hT : IsSpecOfField T), Subsingleton T ∧ Nonempty T := by
    intro T hT
    obtain ⟨K₀, hK₀, ⟨e⟩⟩ := hT
    let _ := hK₀.toField
    let e : T ≅ Spec (CommRingCat.of K₀) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have step1 : ∀ (S' : Scheme.{u}) (hS' : IsSpecOfField S')
      (z' : Z.toSchPseudofunctor.obj ⟨op S'⟩) (L : Scheme.{u}) (hL : Nonempty L)
      (j : L ⟶ S'),
      Lifts L ((Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj z') → Lifts S' z' := by
    intro S' hS' z' L hL j hlift
    obtain ⟨yL, ⟨eL⟩⟩ := hlift
    have hsub' : Subsingleton S' := (hspec hS').1
    let t' := mkHom Z S' z'
    have hrep := hφ.2.2 S' t'
    obtain ⟨R, ⟨U, e, hU⟩⟩ := hrep
    let p : U ⟶ S' := yoneda.preimage (e.inv ≫ R.toBase)
    have hU' : IsOpenImmersion p := hU
    let sndL : (schemeStack S').toSchPseudofunctor.obj ⟨op L⟩ :=
      (show ULift.{u + 1} (Discrete (L ⟶ S')) from ⟨⟨j⟩⟩)
    have hisoL : (φ.app ⟨op L⟩).toFunctor.obj yL ≅
        (t'.app ⟨op L⟩).toFunctor.obj sndL := eL
    haveI : (R.equiv (op L)).EssSurj := (R.isEquivalence (op L)).essSurj
    let q := (R.equiv (op L)).objPreimage ⟨yL, sndL, hisoL⟩
    let q₀ : R.space.obj (op L) := pt R.space q
    let m : L ⟶ U := e.hom.app (op L) q₀
    obtain ⟨l⟩ := hL
    let u₀ : U := m l
    haveI : Nonempty U := ⟨u₀⟩
    have hsurj : Surjective p := inferInstance
    haveI : IsIso p := (isIso_iff_isOpenImmersion_and_surjective p).mpr ⟨hU', hsurj⟩
    let qHom : yoneda.obj S' ⟶ R.space := yoneda.map (inv p) ≫ e.inv
    let q' : R.space.obj (op S') := yonedaEquiv qHom
    let obj := (R.equiv (op S')).obj (show ULift.{u + 1} (Discrete (R.space.obj (op S'))) from ⟨⟨q'⟩⟩)
    have hg0 : R.toBase.app (op S') q' = 𝟙 S' := by
      have h1 : R.toBase.app (op S') q' = yonedaEquiv (qHom ≫ R.toBase) := by
        rw [yonedaEquiv_comp]
      rw [h1]
      have h2 : qHom ≫ R.toBase = 𝟙 (yoneda.obj S') := by
        have hA : e.inv ≫ R.toBase = yoneda.map p :=
          (yoneda.map_preimage (e.inv ≫ R.toBase)).symm
        calc qHom ≫ R.toBase = yoneda.map (inv p) ≫ (e.inv ≫ R.toBase) := by
              simp [qHom, Category.assoc]
          _ = yoneda.map (inv p) ≫ yoneda.map p := by rw [hA]
          _ = yoneda.map (inv p ≫ p) := by rw [← yoneda.map_comp]
          _ = yoneda.map (𝟙 S') := by rw [IsIso.inv_hom_id]
          _ = 𝟙 (yoneda.obj S') := by simp
      rw [h2]
      rfl
    have hg : pt (yoneda.obj S') obj.snd = 𝟙 S' := hg0
    have he2 : (t'.app ⟨op S'⟩).toFunctor.obj obj.snd ≅ z' := by
      change (Z.toSchPseudofunctor.map (pt (yoneda.obj S') obj.snd).op.toLoc).toFunctor.obj z' ≅ z'
      rw [hg]
      exact (Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId ⟨op S'⟩)).app z'
    exact ⟨obj.fst, ⟨obj.iso ≪≫ he2⟩⟩
  have step2one : ∀ {a b : StackFieldPoint Z.toSchPseudofunctor},
      StackPoints.Rel a b → Lifts a.S a.x → Lifts b.S b.x := by
    intro a b h hlift
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
    obtain ⟨y₀, ⟨iso⟩⟩ := hlift
    have h1 : (φ.app ⟨op L⟩).toFunctor.obj
        ((Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y₀) ≅
        (Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((φ.app ⟨op a.S⟩).toFunctor.obj y₀) :=
      (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).app y₀
    have h2 : (Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((φ.app ⟨op a.S⟩).toFunctor.obj y₀) ≅
        (Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x :=
      (Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso iso
    exact step1 b.S b.isSpecOfField b.x L (hspec hL).2 j
      ⟨(Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y₀, ⟨h1 ≪≫ h2 ≪≫ e⟩⟩
  have step2iff : ∀ {a b : StackFieldPoint Z.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel a b → (Lifts a.S a.x ↔ Lifts b.S b.x) := by
    intro a b h
    induction h with
    | refl a => exact Iff.rfl
    | rel a b h =>
      refine ⟨step2one h, step2one ?_⟩
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
      exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hlift0 : Lifts S ((φ.app ⟨op S⟩).toFunctor.obj y) := ⟨y, ⟨Iso.refl _⟩⟩
  have hEq : Relation.EqvGen StackPoints.Rel ⟨Spec (.of K),
        ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, w⟩
      ⟨S, hS, (φ.app ⟨op S⟩).toFunctor.obj y⟩ := StackPoints.mk_eq_mk.mp hpt_eq
  exact (step2iff hEq).mpr hlift0

end HodgeAtoms.Stack.IntegralSubstack
