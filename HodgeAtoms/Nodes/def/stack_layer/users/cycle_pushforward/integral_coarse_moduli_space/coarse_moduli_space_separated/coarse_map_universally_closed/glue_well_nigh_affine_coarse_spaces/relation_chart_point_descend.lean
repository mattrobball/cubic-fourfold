module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import StacksFrontier.AlgebraicGeometry.Descent.Germs.MorphismDescent

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Descent of a chart object along a single étale surjective cover: an object of `W` over `Z`
whose image in `X` is the pullback of a given object `y` over `T` and whose coarse point is the
pullback of a given `u : T ⟶ U` descends to `T`, provided isomorphisms of chart objects lifting
a given isomorphism in `X` and preserving the coarse point are unique and exist
(`hCompare`, from `glueWellNighAffine_localComparison_full` and stabilizer preservation).
The descent datum over `Z ×_T Z` is the `hCompare` isomorphism; its cocycle condition is the
uniqueness in `hCompare`; effectivity is the stack condition for the fppf topology
(`TauCeti.AlgebraicGeometry.StackInGroupoids.isStack`), and the isomorphisms and point equality
over `T` are checked after pullback along the cover, by the sheaf conditions for morphisms in
a stack and for maps into a scheme. This is the single-chart,
single-cover form of the descent step in `glue_well_nigh_affine_coarse_spaces_chart_lifts`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_point_descend"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPoint_descend (X : StackInGroupoids.{u})
    (W : StackInGroupoids.{u})
    (f : StackInGroupoids.Hom W X)
    (U : Scheme.{u})
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hCompare : ∀ (S : Scheme.{u})
      (z z' : W.toSchPseudofunctor.obj ⟨op S⟩),
      pt (yoneda.obj U) (((w.app ⟨op S⟩).toFunctor.obj z)) =
          pt (yoneda.obj U) (((w.app ⟨op S⟩).toFunctor.obj z')) →
      ∀ (e : ((f.app ⟨op S⟩).toFunctor.obj z ≅
          ((f.app ⟨op S⟩).toFunctor.obj z'))),
        ∃! d : z ≅ z',
          (((f.app ⟨op S⟩).toFunctor.map d.hom) = e.hom))
    (T Z : Scheme.{u}) (p : Z ⟶ T) (_het : Etale p) (_hsurj : Surjective p)
    (y : X.toSchPseudofunctor.obj ⟨op T⟩) (u : T ⟶ U)
    (z : W.toSchPseudofunctor.obj ⟨op Z⟩)
    (eZ : ((f.app ⟨op Z⟩).toFunctor.obj z ≅
        (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y))
    (hptZ : pt (yoneda.obj U) (((w.app ⟨op Z⟩).toFunctor.obj z)) = p ≫ u) :
    ∃ (zT : W.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ _e : ((f.app ⟨op T⟩).toFunctor.obj zT ≅ y),
        pt (yoneda.obj U) (((w.app ⟨op T⟩).toFunctor.obj zT)) = u := by
  classical
  haveI : Etale p := _het
  haveI : Surjective p := _hsurj
  -- The coarse point is unchanged by a morphism in `W` (the scheme stack is discrete).
  have hpt_hom : ∀ {S : Scheme.{u}} {a b : W.toSchPseudofunctor.obj ⟨op S⟩} (φ : a ⟶ b),
      pt (yoneda.obj U) (((w.app ⟨op S⟩).toFunctor.obj a)) =
        pt (yoneda.obj U) (((w.app ⟨op S⟩).toFunctor.obj b)) := by
    intro S a b φ
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((w.app ⟨op S⟩).toFunctor.map φ)
  -- The coarse point of a pullback is the pullback of the coarse point.
  have hpt_pull : ∀ {S' S : Scheme.{u}} (g : S' ⟶ S)
      (a : W.toSchPseudofunctor.obj ⟨op S⟩),
      pt (yoneda.obj U) (((w.app ⟨op S'⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a))) =
        g ≫ pt (yoneda.obj U) (((w.app ⟨op S⟩).toFunctor.obj a)) := by
    intro S' S g a
    have h1 := Pseudofunctor.ofPresheaf.eq_of_hom (w.naturalityObjIso g.op.toLoc a).hom
    have h2 := Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U)
      g.op.toLoc ((w.app ⟨op S⟩).toFunctor.obj a)
    exact h1.trans h2
  -- The comparison isomorphism in `X` between the images of the two pullbacks of `z`.
  have eYexists : ∀ (Y : Scheme.{u}) (f₁ f₂ : Y ⟶ Z) (q : Y ⟶ T)
      (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q),
      ∃ e : ((f.app ⟨op Y⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj z) ≅
          (f.app ⟨op Y⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj z)),
        e.hom = (f.naturalityObjIso f₁.op.toLoc z).hom ≫
          ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map eZ.hom) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₁.op.toLoc q.op.toLoc
            (by rw [← hf₁]; rfl)).inv.toNatTrans.app y) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
            (by rw [← hf₂]; rfl)).hom.toNatTrans.app y) ≫
          ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.inv) ≫
          (f.naturalityObjIso f₂.op.toLoc z).inv := by
    intro Y f₁ f₂ q hf₁ hf₂
    refine ⟨(f.naturalityObjIso f₁.op.toLoc z) ≪≫
      ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.mapIso eZ) ≪≫
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp' p.op.toLoc f₁.op.toLoc
        q.op.toLoc (by rw [← hf₁]; rfl))).app y).symm ≪≫
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp' p.op.toLoc f₂.op.toLoc
        q.op.toLoc (by rw [← hf₂]; rfl))).app y) ≪≫
      ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.mapIso eZ.symm) ≪≫
      (f.naturalityObjIso f₂.op.toLoc z).symm, ?_⟩
    simp
  choose eY heY using eYexists
  -- The unique lift to `W` of the comparison isomorphism.
  have key : ∀ (Y : Scheme.{u}) (f₁ f₂ : Y ⟶ Z) (q : Y ⟶ T)
      (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q),
      ∃! d : ((W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj z ≅
          (W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj z),
        ((f.app ⟨op Y⟩).toFunctor.map d.hom) = (eY Y f₁ f₂ q hf₁ hf₂).hom := by
    intro Y f₁ f₂ q hf₁ hf₂
    refine hCompare Y _ _ ?_ (eY Y f₁ f₂ q hf₁ hf₂)
    simp only [hpt_pull, hptZ, ← Category.assoc, hf₁, hf₂]
  choose dY hdY using (fun Y f₁ f₂ q hf₁ hf₂ => (key Y f₁ f₂ q hf₁ hf₂).exists)
  have eY_self : ∀ (Y : Scheme.{u}) (g : Y ⟶ Z) (q : Y ⟶ T) (hg : g ≫ p = q),
      (eY Y g g q hg hg).hom = 𝟙 _ := by
    intro Y g q hg
    rw [heY Y g g q hg hg]
    simp
  have eY_comp : ∀ (Y : Scheme.{u}) (f₁ f₂ f₃ : Y ⟶ Z) (q : Y ⟶ T)
      (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q) (hf₃ : f₃ ≫ p = q),
      (eY Y f₁ f₂ q hf₁ hf₂).hom ≫ (eY Y f₂ f₃ q hf₂ hf₃).hom =
        (eY Y f₁ f₃ q hf₁ hf₃).hom := by
    intro Y f₁ f₂ f₃ q hf₁ hf₂ hf₃
    rw [heY Y f₁ f₂ q hf₁ hf₂, heY Y f₂ f₃ q hf₂ hf₃, heY Y f₁ f₃ q hf₁ hf₃]
    simp [Category.assoc]
  -- The image under `f` of the gluing isomorphism, conjugated to a morphism in `X`
  -- between pullbacks of `f z`: the middle term, with the naturality isos cancelled.
  have hmid : ∀ (Y : Scheme.{u}) (f₁ f₂ : Y ⟶ Z) (q : Y ⟶ T)
      (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q),
      (Pseudofunctor.StrongTrans.mapPullHom f) (dY Y f₁ f₂ q hf₁ hf₂).hom =
        ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map eZ.hom) ≫
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₁.op.toLoc q.op.toLoc
          (by rw [← hf₁]; rfl)).inv.toNatTrans.app y) ≫
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
          (by rw [← hf₂]; rfl)).hom.toNatTrans.app y) ≫
        ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.inv) := by
    intro Y f₁ f₂ q hf₁ hf₂
    rw [f.mapPullHom_def, ← Pseudofunctor.StrongTrans.naturalityObjIso_inv,
      ← Pseudofunctor.StrongTrans.naturalityObjIso_hom, hdY, heY]
    simp
  -- The middle term pulls back to the middle term.
  have hpullmid : ∀ (Y' Y : Scheme.{u}) (g : Y' ⟶ Y) (q : Y ⟶ T) (q' : Y' ⟶ T)
      (hq : g ≫ q = q') (f₁ f₂ : Y ⟶ Z) (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q)
      (gf₁ gf₂ : Y' ⟶ Z) (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂)
      (hg₁ : gf₁ ≫ p = q') (hg₂ : gf₂ ≫ p = q'),
      CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map eZ.hom) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₁.op.toLoc q.op.toLoc
            (by rw [← hf₁]; rfl)).inv.toNatTrans.app y) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
            (by rw [← hf₂]; rfl)).hom.toNatTrans.app y) ≫
          ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.inv))
          g gf₁ gf₂ hgf₁ hgf₂ =
        (((X.toSchPseudofunctor.map gf₁.op.toLoc).toFunctor.map eZ.hom) ≫
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc gf₁.op.toLoc q'.op.toLoc
          (by rw [← hg₁]; rfl)).inv.toNatTrans.app y) ≫
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc gf₂.op.toLoc q'.op.toLoc
          (by rw [← hg₂]; rfl)).hom.toNatTrans.app y) ≫
        ((X.toSchPseudofunctor.map gf₂.op.toLoc).toFunctor.map eZ.inv)) := by
    intro Y' Y g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ hg₁ hg₂
    simp only [CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Functor.map_comp,
      Category.assoc, Pseudofunctor.mapComp'_inv_naturality,
      ← Pseudofunctor.mapComp'_hom_naturality_assoc X.toSchPseudofunctor f₁.op.toLoc
        g.op.toLoc gf₁.op.toLoc (by rw [← hgf₁]; rfl) eZ.hom,
      X.toSchPseudofunctor.mapComp'₀₁₃_inv_app p.op.toLoc f₁.op.toLoc g.op.toLoc q.op.toLoc
        gf₁.op.toLoc q'.op.toLoc (by rw [← hf₁]; rfl) (by rw [← hgf₁]; rfl)
        (by rw [← hg₁]; rfl),
      X.toSchPseudofunctor.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app_assoc p.op.toLoc f₂.op.toLoc
        g.op.toLoc q.op.toLoc gf₂.op.toLoc q'.op.toLoc (by rw [← hf₂]; rfl)
        (by rw [← hgf₂]; rfl) (by rw [← hq]; rfl)]
  -- The descent datum for `W` along `p`: object `z`, gluing isomorphisms `dY`.
  let D : W.toSchPseudofunctor.DescentData (fun _ : Unit => p) :=
    { obj := fun _ => z
      hom := fun {Y} q {i₁ i₂} f₁ f₂ hf₁ hf₂ => (dY Y f₁ f₂ q hf₁ hf₂).hom
      pullHom_hom := by
        intro Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        have hg₁ : gf₁ ≫ p = q' := by rw [← hgf₁, Category.assoc, hf₁, hq]
        have hg₂ : gf₂ ≫ p = q' := by rw [← hgf₂, Category.assoc, hf₂, hq]
        let d' : ((W.toSchPseudofunctor.map gf₁.op.toLoc).toFunctor.obj z ≅
            (W.toSchPseudofunctor.map gf₂.op.toLoc).toFunctor.obj z) :=
          (Cat.Hom.toNatIso (W.toSchPseudofunctor.mapComp' f₁.op.toLoc g.op.toLoc
            gf₁.op.toLoc (by rw [← hgf₁]; rfl))).app z ≪≫
          ((W.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso (dY Y f₁ f₂ q hf₁ hf₂)) ≪≫
          ((Cat.Hom.toNatIso (W.toSchPseudofunctor.mapComp' f₂.op.toLoc g.op.toLoc
            gf₂.op.toLoc (by rw [← hgf₂]; rfl))).app z).symm
        have hd'hom : d'.hom =
            CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom
              (dY Y f₁ f₂ q hf₁ hf₂).hom g gf₁ gf₂ hgf₁ hgf₂ := by
          simp [d', CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
        have hd'f : ((f.app ⟨op Y'⟩).toFunctor.map d'.hom) =
            (eY Y' gf₁ gf₂ q' hg₁ hg₂).hom := by
          have hconj : (f.naturalityObjIso gf₁.op.toLoc z).inv ≫
                ((f.app ⟨op Y'⟩).toFunctor.map d'.hom) ≫
                (f.naturalityObjIso gf₂.op.toLoc z).hom =
              (f.naturalityObjIso gf₁.op.toLoc z).inv ≫ (eY Y' gf₁ gf₂ q' hg₁ hg₂).hom ≫
                (f.naturalityObjIso gf₂.op.toLoc z).hom := by
            have e1 : (f.naturalityObjIso gf₁.op.toLoc z).inv ≫
                  ((f.app ⟨op Y'⟩).toFunctor.map d'.hom) ≫
                  (f.naturalityObjIso gf₂.op.toLoc z).hom =
                (Pseudofunctor.StrongTrans.mapPullHom f) d'.hom := by
              rw [f.mapPullHom_def, ← Pseudofunctor.StrongTrans.naturalityObjIso_inv,
                ← Pseudofunctor.StrongTrans.naturalityObjIso_hom]
            have e2 : (f.naturalityObjIso gf₁.op.toLoc z).inv ≫
                  (eY Y' gf₁ gf₂ q' hg₁ hg₂).hom ≫
                  (f.naturalityObjIso gf₂.op.toLoc z).hom =
                ((X.toSchPseudofunctor.map gf₁.op.toLoc).toFunctor.map eZ.hom) ≫
                ((X.toSchPseudofunctor.mapComp' p.op.toLoc gf₁.op.toLoc q'.op.toLoc
                  (by rw [← hg₁]; rfl)).inv.toNatTrans.app y) ≫
                ((X.toSchPseudofunctor.mapComp' p.op.toLoc gf₂.op.toLoc q'.op.toLoc
                  (by rw [← hg₂]; rfl)).hom.toNatTrans.app y) ≫
                ((X.toSchPseudofunctor.map gf₂.op.toLoc).toFunctor.map eZ.inv) := by
              rw [heY]
              simp
            rw [e1, e2, hd'hom, f.mapPullHom_pullHom, hmid,
              hpullmid Y' Y g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ hg₁ hg₂]
          have hcc := congrArg (fun t => (f.naturalityObjIso gf₁.op.toLoc z).hom ≫ t ≫
            (f.naturalityObjIso gf₂.op.toLoc z).inv) hconj
          simpa using hcc
        have hd'eq : d' = dY Y' gf₁ gf₂ q' hg₁ hg₂ :=
          (key Y' gf₁ gf₂ q' hg₁ hg₂).unique hd'f (hdY Y' gf₁ gf₂ q' hg₁ hg₂)
        show CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (dY Y f₁ f₂ q hf₁ hf₂).hom g gf₁ gf₂ hgf₁ hgf₂ =
          (dY Y' gf₁ gf₂ q' hg₁ hg₂).hom
        rw [← hd'hom, hd'eq]
      hom_self := by
        intro Y q i g hg
        show (dY Y g g q hg hg).hom = 𝟙 _
        have h1 : dY Y g g q hg hg = Iso.refl _ :=
          (key Y g g q hg hg).unique (hdY Y g g q hg hg) (by simp [eY_self])
        rw [h1]
        rfl
      hom_comp := by
        intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
        show (dY Y f₁ f₂ q hf₁ hf₂).hom ≫ (dY Y f₂ f₃ q hf₂ hf₃).hom =
          (dY Y f₁ f₃ q hf₁ hf₃).hom
        have h1 : (dY Y f₁ f₂ q hf₁ hf₂) ≪≫ (dY Y f₂ f₃ q hf₂ hf₃) =
            dY Y f₁ f₃ q hf₁ hf₃ := by
          refine (key Y f₁ f₃ q hf₁ hf₃).unique ?_ (hdY Y f₁ f₃ q hf₁ hf₃)
          show (f.app ⟨op Y⟩).toFunctor.map
              ((dY Y f₁ f₂ q hf₁ hf₂) ≪≫ (dY Y f₂ f₃ q hf₂ hf₃)).hom =
            (eY Y f₁ f₃ q hf₁ hf₃).hom
          rw [Iso.trans_hom, Functor.map_comp, hdY, hdY, eY_comp]
        rw [← Iso.trans_hom, h1] }
  -- Effectivity: `p` is an fppf cover, and `W` and `X` are stacks.
  have hp_cov : Sieve.generate (Presieve.ofArrows (fun _ : Unit => Z) (fun _ => p)) ∈
      Scheme.fppfTopology T := by
    have hmem : Presieve.ofArrows (fun _ : Unit => Z) (fun _ => p) ∈
        Scheme.fppfPrecoverage T := by
      refine ⟨?_, ?_⟩
      · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
        intro t
        obtain ⟨w, hw⟩ := p.surjective t
        refine ⟨Z, p, ?_, w, hw⟩
        exact Presieve.ofArrows.mk Unit.unit
      · intro Y g hg
        obtain ⟨i, rfl⟩ := hg
        exact ⟨inferInstance, inferInstance⟩
    exact Precoverage.generate_mem_toGrothendieck hmem
  haveI : W.toSchPseudofunctor.IsStack Scheme.fppfTopology := W.isStack
  haveI : X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.isStack
  have hEqW : (W.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).IsEquivalence :=
    (W.toSchPseudofunctor.isStackFor_ofArrows_iff (fun _ : Unit => p)).mp
      (W.toSchPseudofunctor.isStackFor _ hp_cov)
  have hEqX : (X.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).IsEquivalence :=
    (X.toSchPseudofunctor.isStackFor_ofArrows_iff (fun _ : Unit => p)).mp
      (X.toSchPseudofunctor.isStackFor _ hp_cov)
  haveI := hEqW
  haveI := hEqX
  let zT := (W.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).objPreimage D
  let αiso := (W.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).objObjPreimageIso D
  let α : ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj zT ≅ z) :=
    Pseudofunctor.DescentData.isoApp αiso Unit.unit
  -- The image under `f` of the descent datum is the datum of `y`.
  let DX := (f.mapDescentData (fun _ : Unit => p)).obj D
  have hDXy : DX ≅ Pseudofunctor.DescentData.ofObj y := by
    refine Pseudofunctor.DescentData.isoMk (fun _ => eZ) ?_
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    have hDX : DX.hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ =
        ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map eZ.hom) ≫
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₁.op.toLoc q.op.toLoc
          (by rw [← hf₁]; rfl)).inv.toNatTrans.app y) ≫
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
          (by rw [← hf₂]; rfl)).hom.toNatTrans.app y) ≫
        ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.inv) :=
      hmid Y f₁ f₂ q hf₁ hf₂
    rw [hDX]
    simp only [Pseudofunctor.DescentData.ofObj_hom, Category.assoc]
    have hcancel : ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.inv) ≫
        ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.hom) = 𝟙 _ :=
      Iso.inv_hom_id_map eZ _
    calc ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map eZ.hom) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₁.op.toLoc q.op.toLoc
            (by rw [← hf₁]; rfl)).inv.toNatTrans.app y) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
            (by rw [← hf₂]; rfl)).hom.toNatTrans.app y)
        = (((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map eZ.hom) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₁.op.toLoc q.op.toLoc
            (by rw [← hf₁]; rfl)).inv.toNatTrans.app y) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
            (by rw [← hf₂]; rfl)).hom.toNatTrans.app y)) ≫ 𝟙 _ :=
        (Category.comp_id _).symm
      _ = (((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map eZ.hom) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₁.op.toLoc q.op.toLoc
            (by rw [← hf₁]; rfl)).inv.toNatTrans.app y) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
            (by rw [← hf₂]; rfl)).hom.toNatTrans.app y)) ≫
          (((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.inv) ≫
            ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.hom)) := by
        exact (congrArg _ hcancel).symm
      _ = ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map eZ.hom) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₁.op.toLoc q.op.toLoc
            (by rw [← hf₁]; rfl)).inv.toNatTrans.app y) ≫
          ((X.toSchPseudofunctor.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
            (by rw [← hf₂]; rfl)).hom.toNatTrans.app y) ≫
          ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.inv) ≫
          ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map eZ.hom) := by
        simp only [Category.assoc]
  let Ψ := ((f.toDescentDataCompMapDescentDataIso (fun _ : Unit => p)).app zT).inv ≫
    ((f.mapDescentData (fun _ : Unit => p)).map αiso.hom) ≫ hDXy.hom ≫
    (eqToIso (Pseudofunctor.toDescentData_obj X.toSchPseudofunctor
      (fun _ : Unit => p) y)).symm.hom
  let φX : ((f.app ⟨op T⟩).toFunctor.obj zT ⟶ y) :=
    (X.toSchPseudofunctor.toDescentData (fun _ : Unit => p)).preimage Ψ
  haveI : IsGroupoid (X.toSchPseudofunctor.obj ⟨op T⟩) := X.isGroupoid T
  refine ⟨zT, asIso φX, ?_⟩
  apply Stacks.AlgebraicGeometry.eq_of_comp_eq_of_surjective_of_flat p
  rw [← hpt_pull p zT, hpt_hom α.hom]
  exact hptZ

end HodgeAtoms.Stack
