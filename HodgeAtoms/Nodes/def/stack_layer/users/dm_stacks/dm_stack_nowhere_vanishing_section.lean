module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_component
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.cover_one_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The underlying morphism of algebraic spaces of `G.map f` is étale, for every inclusion
`f : W ⟶ V` of opens of `U`. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.map_is_etale"]
theorem openRestriction_map_isEtale (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (G : U.Opens ⥤ AlgebraicSpaceEtaleObject Y)
    (e : G ⋙ ({ obj := fun V => V.V
                map := fun f => EtaleSiteHom.φ f
                map_id := fun V => rfl
                map_comp := fun f g => rfl } :
        AlgebraicSpaceEtaleObject Y ⥤ AlgSpace.{u}) ≅
      U.restrictFunctor ⋙ Over.forget U ⋙ AlgSpace.ofScheme) {W V : U.Opens} (f : W ⟶ V) :
    IsEtaleSpaceHom (EtaleSiteHom.φ (G.map f)) := by
  have iso_etale : ∀ {A B : AlgSpace.{u}} (i : A ≅ B), IsEtaleSpaceHom i.hom := by
    intro A B i
    refine isEtaleSpaceHom_of_isPullback i.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  have hmidEtale : Etale ((U.restrictFunctor ⋙ Over.forget U).map f) := by
    change Etale (U.homOfLE f.le)
    infer_instance
  have hmid : IsEtaleSpaceHom
      (AlgSpace.ofScheme.map ((U.restrictFunctor ⋙ Over.forget U).map f)) :=
    (schemeYoneda_morphism_isEtale_iff ((U.restrictFunctor ⋙ Over.forget U).obj V) _ _).1
      hmidEtale
  have hnat : EtaleSiteHom.φ (G.map f) ≫ (e.app V).hom =
      (e.app W).hom ≫ AlgSpace.ofScheme.map ((U.restrictFunctor ⋙ Over.forget U).map f) := by
    simpa using e.hom.naturality f
  have hcomp : EtaleSiteHom.φ (G.map f) =
      (e.app W).hom ≫ AlgSpace.ofScheme.map ((U.restrictFunctor ⋙ Over.forget U).map f) ≫
        (e.app V).inv := by
    calc
      _ = EtaleSiteHom.φ (G.map f) ≫ (e.app V).hom ≫ (e.app V).inv := by simp
      _ = _ := by exact congrArg (fun g => g ≫ (e.app V).inv) hnat
  rw [hcomp]
  simpa only [Category.assoc] using
    isEtaleSpaceHom_comp ((e.app W).hom ≫
      AlgSpace.ofScheme.map ((U.restrictFunctor ⋙ Over.forget U).map f)) (e.app V).inv
      (isEtaleSpaceHom_comp _ _ (iso_etale (e.app W)) hmid)
      (iso_etale (e.app V).symm)

/-- The level-0 piece of a Zariski 1-hypercover, mapped by `G`, is an étale covering presieve. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.cover_zero"]
theorem openRestriction_cover_zero (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (G : U.Opens ⥤ AlgebraicSpaceEtaleObject Y)
    (e : G ⋙ ({ obj := fun V => V.V
                map := fun f => EtaleSiteHom.φ f
                map_id := fun V => rfl
                map_comp := fun f g => rfl } :
        AlgebraicSpaceEtaleObject Y ⥤ AlgSpace.{u}) ≅
      U.restrictFunctor ⋙ Over.forget U ⋙ AlgSpace.ofScheme) {X : U.Opens}
    (E : (Opens.grothendieckTopology U).OneHypercover X) :
    (E.toPreOneHypercover.map G).presieve₀ ∈ etalePrecoverage Y (G.obj X) := by
  let F : AlgebraicSpaceEtaleObject Y ⥤ AlgSpace.{u} :=
    { obj := fun V => V.V
      map := fun f => EtaleSiteHom.φ f
      map_id := fun V => rfl
      map_comp := fun f g => rfl }
  let R := U.restrictFunctor ⋙ Over.forget U
  have iso_etale : ∀ {A B : AlgSpace.{u}} (i : A ≅ B), IsEtaleSpaceHom i.hom := by
    intro A B i
    refine isEtaleSpaceHom_of_isPullback i.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  have schemePoint_surj : ∀ (T : Scheme.{u}) (p : Points (yoneda.obj T)),
      ∃ x : T, schemePoint T x = p := by
    intro T p
    refine Points.ind (fun fp => ?_) p
    obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let e : fp.S ≅ Spec (CommRingCat.of K) := e
    let s0 : fp.S := e.inv default
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  have schemePoint_map {A B : Scheme.{u}} (f : A ⟶ B) (a : A) :
      Points.map (yoneda.map f) (schemePoint A a) = schemePoint B (f a) := by
    simp only [schemePoint, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (A.residueField a),
      ⟨A.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f.residueFieldMap a), ?_⟩
    simpa using (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f a).symm
  constructor
  · intro W g hg
    let i := hg.idx
    have hdom := hg.obj_idx
    have hfac : g = eqToHom hdom.symm ≫ (E.toPreOneHypercover.map G).f i :=
      hg.eq_eqToHom_comp_hom_idx
    rw [hfac]
    change IsEtaleSpaceHom
      (EtaleSiteHom.φ (eqToHom hdom.symm) ≫ EtaleSiteHom.φ (G.map (E.f i)))
    exact isEtaleSpaceHom_comp _ _
      (iso_etale (F.mapIso (eqToIso hdom.symm)))
      (openRestriction_map_isEtale Y U G e (E.f i))
  · intro x
    let xS := Points.map (e.app X).hom.hom x
    obtain ⟨z, hz⟩ := schemePoint_surj (R.obj X) xS
    obtain ⟨Z, a, ha, hzZ⟩ :=
      (Opens.mem_grothendieckTopology (T := U)).mp E.mem₀ z.1 z.property
    obtain ⟨i, k, _⟩ :=
      (Sieve.mem_ofArrows_iff (Y := fun i : E.I₀ => E.X i) (f := E.f) a).mp ha
    have hzi : z.1 ∈ E.X i := k.le hzZ
    let zi : (R.obj (E.X i)) := ⟨z.1, hzi⟩
    have hRmap : R.map (E.f i) zi = z := by
      apply Subtype.ext
      change ((U.homOfLE (E.f i).le) zi).val = z.val
      rw [Scheme.homOfLE_apply]
    let y : Points (G.obj (E.X i)).V.obj :=
      Points.map (e.app (E.X i)).inv.hom (schemePoint (R.obj (E.X i)) zi)
    have hNat : (EtaleSiteHom.φ (G.map (E.f i))).hom ≫ (e.app X).hom.hom =
        (e.app (E.X i)).hom.hom ≫
          (AlgSpace.ofScheme.map (R.map (E.f i))).hom :=
      congrArg (fun q => q.hom) (e.hom.naturality (E.f i))
    have hy : Points.map (e.app (E.X i)).hom.hom y =
        schemePoint (R.obj (E.X i)) zi := by
      change Points.map (e.app (E.X i)).hom.hom
        (Points.map (e.app (E.X i)).inv.hom (schemePoint (R.obj (E.X i)) zi)) = _
      have hi : (e.app (E.X i)).inv.hom ≫ (e.app (E.X i)).hom.hom = 𝟙 _ := by
        simpa using congrArg (fun q => q.hom) (Iso.inv_hom_id (e.app (E.X i)))
      rw [← pointsMap_comp (e.app (E.X i)).inv.hom
        (e.app (E.X i)).hom.hom (schemePoint (R.obj (E.X i)) zi)]
      rw [hi]
      exact pointsMap_id _ _
    have himage : Points.map (e.app X).hom.hom
        (Points.map (EtaleSiteHom.φ (G.map (E.f i))).hom y) =
        Points.map (e.app X).hom.hom x := by
      rw [← pointsMap_comp (EtaleSiteHom.φ (G.map (E.f i))).hom
        (e.app X).hom.hom y]
      rw [hNat]
      rw [pointsMap_comp (e.app (E.X i)).hom.hom
        (AlgSpace.ofScheme.map (R.map (E.f i))).hom y]
      rw [hy]
      change Points.map (yoneda.map (R.map (E.f i)))
        (schemePoint (R.obj (E.X i)) zi) = Points.map (e.app X).hom.hom x
      rw [schemePoint_map, hRmap, hz]
    have hcancel : Points.map (EtaleSiteHom.φ (G.map (E.f i))).hom y = x := by
      have h := congrArg (Points.map (e.app X).inv.hom) himage
      have hi : (e.app X).hom.hom ≫ (e.app X).inv.hom = 𝟙 _ := by
        simpa using congrArg (fun q => q.hom) (Iso.hom_inv_id (e.app X))
      simpa only [← pointsMap_comp, Category.assoc, hi, Category.comp_id, pointsMap_id] using h
    refine ⟨G.obj (E.X i), G.map (E.f i), ⟨i⟩, y, hcancel⟩

/-- The level-1 piece of a Zariski 1-hypercover, mapped by `G`, is an étale covering sieve. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.cover_one"]
theorem openRestriction_cover_one (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (G : U.Opens ⥤ AlgebraicSpaceEtaleObject Y)
    (e : G ⋙ ({ obj := fun V => V.V
                map := fun f => EtaleSiteHom.φ f
                map_id := fun V => rfl
                map_comp := fun f g => rfl } :
        AlgebraicSpaceEtaleObject Y ⥤ AlgSpace.{u}) ≅
      U.restrictFunctor ⋙ Over.forget U ⋙ AlgSpace.ofScheme) {X : U.Opens}
    (E : (Opens.grothendieckTopology U).OneHypercover X)
    (i₁ i₂ : E.I₀) {W : AlgebraicSpaceEtaleObject Y} (p₁ : W ⟶ G.obj (E.X i₁))
    (p₂ : W ⟶ G.obj (E.X i₂)) (w : p₁ ≫ G.map (E.f i₁) = p₂ ≫ G.map (E.f i₂)) :
    (E.toPreOneHypercover.map G).sieve₁ p₁ p₂ ∈ etaleTopology Y W := by
  letI : HasPullbacks (AlgebraicSpaceEtaleObject Y) := etaleSite_hasPullbacks Y
  have hcover := (etaleTopology Y).pullback_stable
    (pullback.lift p₁ p₂ w)
    (openRestriction_cover_one_pullback Y U G e E i₁ i₂)
  rw [(E.toPreOneHypercover.map G).sieve₁_eq_pullback_sieve₁' p₁ p₂ w]
  exact hcover


/-- A commuting triangle of schemes gives the canonical compatible modification after
postcomposition with a morphism to a pseudofunctor. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.triangle_naturality"]
theorem schemeTriangle_naturality (Y : SchPseudofunctor.{u}) (U S T : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (r : S ⟶ U) (s : T ⟶ U) (f : S ⟶ T) (h : f ≫ s = r)
    (α : ∀ (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ S),
      (u.app ⟨B⟩).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk (x ≫ r))) ≅
        (u.app ⟨B⟩).toFunctor.obj (ULift.up.{u + 1} (Discrete.mk ((x ≫ f) ≫ s))))
    (hα : ∀ B x, α B x = (u.app ⟨B⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun x => ULift.up.{u + 1} (Discrete.mk x))
        (by rw [Category.assoc, h]))))
    {B B' : Scheme.{u}ᵒᵖ} (k : B ⟶ B') (x : B.unop ⟶ S) :
    (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map r)).vcomp u).naturality
        k.toLoc).hom.toNatTrans.app
        (ULift.up.{u + 1} (Discrete.mk x)) ≫ (Y.map k.toLoc).toFunctor.map (α B x).hom =
      (α B' (k.unop ≫ x)).hom ≫
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map s)).vcomp u).app
            ⟨B'⟩).toFunctor.map
          (⟨by simp only [Category.assoc]⟩ :
            (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ x) ≫ f))) ⟶
              (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ (x ≫ f))))) ≫
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map s)).vcomp u).naturality
            k.toLoc).hom.toNatTrans.app
          (ULift.up.{u + 1} (Discrete.mk (x ≫ f))) := by
  have hr (V : Scheme.{u}) (g : V ⟶ U) (z : B.unop ⟶ V) :=
    schemeComposite_naturality_component Y U V u g k z
  have ha (C : Scheme.{u}ᵒᵖ) (z : C.unop ⟶ S) :
      (α C z).hom = (u.app ⟨C⟩).toFunctor.map
        (⟨by simp only [Category.assoc, h]⟩ : (ULift.up.{u + 1} (Discrete.mk (z ≫ r))) ⟶
          (ULift.up.{u + 1} (Discrete.mk ((z ≫ f) ≫ s)))) := by
    rw [hα]
    apply congrArg (u.app ⟨C⟩).toFunctor.map
    exact Discrete.hom_eq
  rw [hr S r x, hr T s (x ≫ f), ha, ha]
  change ((u.app ⟨B'⟩).toFunctor.map
    (⟨by simp only [Category.assoc]⟩ : (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ x) ≫ r))) ⟶
      (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ (x ≫ r))))) ≫
    (u.naturality k.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk (x ≫ r)))) ≫
    (Y.map k.toLoc).toFunctor.map ((u.app ⟨B⟩).toFunctor.map
      (⟨by simp only [Category.assoc, h]⟩ : (ULift.up.{u + 1} (Discrete.mk (x ≫ r))) ⟶ (ULift.up.{u + 1} (Discrete.mk ((x ≫ f) ≫ s))))) =
    (u.app ⟨B'⟩).toFunctor.map
      (⟨by simp only [Category.assoc, h]⟩ : (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ x) ≫ r))) ⟶
        (ULift.up.{u + 1} (Discrete.mk (((k.unop ≫ x) ≫ f) ≫ s)))) ≫
    (u.app ⟨B'⟩).toFunctor.map
      (⟨by simp only [Category.assoc]⟩ : (ULift.up.{u + 1} (Discrete.mk (((k.unop ≫ x) ≫ f) ≫ s))) ⟶
        (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ (x ≫ f)) ≫ s)))) ≫
    (u.app ⟨B'⟩).toFunctor.map
      (⟨by simp only [Category.assoc]⟩ : (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ (x ≫ f)) ≫ s))) ⟶
        (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ ((x ≫ f) ≫ s))))) ≫
    (u.naturality k.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk ((x ≫ f) ≫ s)))
  have hn := (u.naturality k.toLoc).hom.toNatTrans.naturality
    (⟨by simp only [Category.assoc, h]⟩ :
      (ULift.up.{u + 1} (Discrete.mk (x ≫ r))) ⟶ (ULift.up.{u + 1} (Discrete.mk ((x ≫ f) ≫ s))))
  change (u.app ⟨B'⟩).toFunctor.map
    (⟨by simp only [Category.assoc, h]⟩ : (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ (x ≫ r)))) ⟶
      (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ ((x ≫ f) ≫ s))))) ≫
    (u.naturality k.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk ((x ≫ f) ≫ s))) =
    (u.naturality k.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk (x ≫ r))) ≫
    (Y.map k.toLoc).toFunctor.map ((u.app ⟨B⟩).toFunctor.map
      (⟨by simp only [Category.assoc, h]⟩ : (ULift.up.{u + 1} (Discrete.mk (x ≫ r))) ⟶ (ULift.up.{u + 1} (Discrete.mk ((x ≫ f) ≫ s))))) at hn
  let a : (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ x) ≫ r))) ⟶ (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ (x ≫ r)))) := ⟨by simp only [Category.assoc]⟩
  let b : (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ (x ≫ r)))) ⟶ (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ ((x ≫ f) ≫ s)))) := ⟨by simp only [Category.assoc, h]⟩
  let c : (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ x) ≫ r))) ⟶ (ULift.up.{u + 1} (Discrete.mk (((k.unop ≫ x) ≫ f) ≫ s))) := ⟨by simp only [Category.assoc, h]⟩
  let d : (ULift.up.{u + 1} (Discrete.mk (((k.unop ≫ x) ≫ f) ≫ s))) ⟶ (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ (x ≫ f)) ≫ s))) := ⟨by simp only [Category.assoc]⟩
  let e : (ULift.up.{u + 1} (Discrete.mk ((k.unop ≫ (x ≫ f)) ≫ s))) ⟶ (ULift.up.{u + 1} (Discrete.mk (k.unop ≫ ((x ≫ f) ≫ s)))) := ⟨by simp only [Category.assoc]⟩
  have hm : a ≫ b = c ≫ d ≫ e := by
    exact Discrete.hom_eq
  have hf : (u.app ⟨B'⟩).toFunctor.map a ≫ (u.app ⟨B'⟩).toFunctor.map b =
      (u.app ⟨B'⟩).toFunctor.map c ≫ (u.app ⟨B'⟩).toFunctor.map d ≫
        (u.app ⟨B'⟩).toFunctor.map e := by
    calc
      _ = (u.app ⟨B'⟩).toFunctor.map (a ≫ b) := ((u.app ⟨B'⟩).toFunctor.map_comp a b).symm
      _ = (u.app ⟨B'⟩).toFunctor.map (c ≫ d ≫ e) := congrArg _ hm
      _ = _ := ((u.app ⟨B'⟩).toFunctor.map_comp c (d ≫ e)).trans
        (congrArg _ ((u.app ⟨B'⟩).toFunctor.map_comp d e))
  calc
    _ = (u.app ⟨B'⟩).toFunctor.map a ≫
          ((u.naturality k.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk (x ≫ r))) ≫
           (Y.map k.toLoc).toFunctor.map ((u.app ⟨B⟩).toFunctor.map
            (⟨by simp only [Category.assoc, h]⟩ : (ULift.up.{u + 1} (Discrete.mk (x ≫ r))) ⟶ (ULift.up.{u + 1} (Discrete.mk ((x ≫ f) ≫ s)))))) := Category.assoc _ _ _
    _ = (u.app ⟨B'⟩).toFunctor.map a ≫
          ((u.app ⟨B'⟩).toFunctor.map b ≫
            (u.naturality k.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk ((x ≫ f) ≫ s)))) := congrArg _ hn.symm
    _ = _ := ((Category.assoc _ _ _).symm.trans
      (congrArg (fun t => t ≫ (u.naturality k.toLoc).hom.toNatTrans.app
        (ULift.up.{u + 1} (Discrete.mk ((x ≫ f) ≫ s)))) hf)).trans ((Category.assoc _ _ _).trans
          (congrArg (fun t => (u.app ⟨B'⟩).toFunctor.map c ≫ t) (Category.assoc _ _ _)))


end HodgeAtoms.Stack
