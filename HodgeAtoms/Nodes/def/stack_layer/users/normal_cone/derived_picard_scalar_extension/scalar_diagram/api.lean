module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

/-- An equality morphism between members of a family of lax monoidal functors is monoidal. -/
private theorem isMonoidal_eqToHom_family {A B : Type*} [Category A] [MonoidalCategory A]
    [Category B] [MonoidalCategory B] {ι : Type*} (F : ι → (A ⥤ B)) [∀ i, (F i).LaxMonoidal]
    {i j : ι} (h : i = j) : NatTrans.IsMonoidal (eqToHom (congrArg F h)) := by
  subst h
  rw [eqToHom_refl]
  infer_instance

open Functor in
/-- The composition constraint of a scalar diagram is monoidal when its restriction, product
and scalar-restriction comparisons are. -/
private theorem isMonoidal_scalarComp {X Y Z : Type*} [Category X] [MonoidalCategory X]
    [Category Y] [MonoidalCategory Y] [Category Z] [MonoidalCategory Z]
    (Rh : X ⥤ Z) (Rf : X ⥤ Y) (Rg : Y ⥤ Z) (Sf : Y ⥤ Y) (Sg Sr : Z ⥤ Z)
    {ι : Type*} (T : ι → (Z ⥤ Z)) {a b : ι} (h : a = b)
    [Rh.LaxMonoidal] [Rf.LaxMonoidal] [Rg.LaxMonoidal] [Sf.LaxMonoidal] [Sg.LaxMonoidal]
    [Sr.LaxMonoidal] [hT : ∀ i, (T i).LaxMonoidal]
    (m : Rh ≅ Rf ⋙ Rg) (μ : T b ≅ Sr ⋙ Sg) (ρ : Sf ⋙ Rg ≅ Rg ⋙ Sr)
    (hm : NatTrans.IsMonoidal m.hom) (hμ : NatTrans.IsMonoidal μ.hom)
    (hρ : NatTrans.IsMonoidal ρ.hom)
    (E : Rh ⋙ T a ≅ Rh ⋙ T b) (hE : E.hom = eqToHom (congrArg (fun i => Rh ⋙ T i) h)) :
    NatTrans.IsMonoidal
      (E ≪≫ isoWhiskerRight m (T b) ≪≫ Functor.associator Rf Rg (T b) ≪≫
        isoWhiskerLeft Rf (isoWhiskerLeft Rg μ) ≪≫
        isoWhiskerLeft Rf (Functor.associator Rg Sr Sg).symm ≪≫
        isoWhiskerLeft Rf (isoWhiskerRight ρ.symm Sg) ≪≫
        isoWhiskerLeft Rf (Functor.associator Sf Rg Sg) ≪≫
        (Functor.associator Rf Sf (Rg ⋙ Sg)).symm).hom := by
  subst h
  have hE' : E.hom = 𝟙 _ := by rw [hE, eqToHom_refl]
  simp only [Iso.trans_hom, hE', Iso.symm_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom]
  infer_instance

/-- Monoidality of a comparison with a composite only depends on the monoidal structures up
to equality. -/
private theorem isMonoidal_of_monoidal_eq {X Y Z : Type*} [Category X] [MonoidalCategory X]
    [Category Y] [MonoidalCategory Y] [Category Z] [MonoidalCategory Z]
    {G : X ⥤ Y} {H : Y ⥤ Z} {F : X ⥤ Z} (α : F ⟶ G ⋙ H)
    {i j : G.Monoidal} {k l : H.Monoidal} {m n : F.Monoidal}
    (h₁ : i = j) (h₂ : k = l) (h₃ : m = n)
    (hα : letI := j; letI := l; letI := n; NatTrans.IsMonoidal α) :
    letI := i; letI := k; letI := m; NatTrans.IsMonoidal α := by
  subst h₁ h₂ h₃
  exact hα

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) (d : Arrow (SheafOfModules.{w} O))

/-- The composition constraint of the quotient stack is monoidal, for the chosen monoidal
structures of its restriction functors. -/
private theorem scalarDiagram_isMonoidal_mapComp {c₁ c₂ c₃ : C} (f : c₂ ⟶ c₁) (g : c₃ ⟶ c₂) :
    letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d.hom)) c
    letI : ∀ {U V : C} (g : V ⟶ U), (R J O d g).Monoidal :=
      fun g => Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d.hom))))).2 g.op.toLoc.as.unop)
    NatTrans.IsMonoidal (show R J O d (g ≫ f) ⟶ R J O d f ⋙ R J O d g from
      ((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map d.hom)).mapComp
        f.op.toLoc g.op.toLoc).hom.toNatTrans) :=
  (quotientRestriction_coherence_monoidal J ((SheafOfModules.toSheaf O).map d.hom)).2 f g

/-- The monoidal structure of quotient restriction is the one chosen by the Picard structure
theorem. -/
private theorem scalarDiagram_restriction_eq {U V : C} (g : V ⟶ U) :
    letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d.hom)) c
    (quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
        g.op.toLoc : (R J O d g).Monoidal) =
      (Classical.choose ((Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (abelianQuotientStack_picardStructure J _ _
          ((SheafOfModules.toSheaf O).map d.hom))))).2 g.op.toLoc.as.unop) : (R J O d g).Monoidal) := by
  rfl

/-- The composition comparison of the quotient stack is monoidal for quotient restriction. -/
private theorem scalarDiagram_isMonoidal_mapComp_qp {c₁ c₂ c₃ : C} (f : c₂ ⟶ c₁) (g : c₃ ⟶ c₂) :
    letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d.hom)) c
    letI : ∀ {U V : C} (g : V ⟶ U), (R J O d g).Monoidal :=
      fun g => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
        g.op.toLoc
    NatTrans.IsMonoidal (show R J O d (g ≫ f) ⟶ R J O d f ⋙ R J O d g from
      ((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map d.hom)).mapComp
        f.op.toLoc g.op.toLoc).hom.toNatTrans) := by
  letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map d.hom)) c
  exact isMonoidal_of_monoidal_eq _ (scalarDiagram_restriction_eq J O d f)
    (scalarDiagram_restriction_eq J O d g) (scalarDiagram_restriction_eq J O d (g ≫ f))
    (scalarDiagram_isMonoidal_mapComp J O d f g)

/-- The composition constraint of the scalar action diagram is monoidal. -/
private theorem scalarDiagram_isMonoidal_comp {c₁ c₂ c₃ : C} (f : c₂ ⟶ c₁) (g : c₃ ⟶ c₂)
    (s : O.obj.obj (op c₂)) (t a : O.obj.obj (op c₃)) (h : a = t * O.obj.map g.op s) :
    letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d.hom)) c
    letI : ∀ c : C, SymmetricCategory (Q J O d c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map d.hom))) c
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (S J O d c s).Braided :=
      fun c s => scalarChosenBraided d.hom c s
    letI : ∀ {U V : C} (g : V ⟶ U), (R J O d g).Monoidal :=
      fun g => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
        g.op.toLoc
    ∀ (E : R J O d (g ≫ f) ⋙ S J O d c₃ a ≅
        R J O d (g ≫ f) ⋙ S J O d c₃ (t * O.obj.map g.op s)),
      E.hom = eqToHom (congrArg (fun u => R J O d (g ≫ f) ⋙ S J O d c₃ u) h) →
    NatTrans.IsMonoidal
      (E ≪≫ Functor.isoWhiskerRight (show R J O d (g ≫ f) ≅ R J O d f ⋙ R J O d g from
        Cat.Hom.toNatIso ((abelianQuotientStack J _ _
          ((SheafOfModules.toSheaf O).map d.hom)).mapComp f.op.toLoc g.op.toLoc))
        (S J O d c₃ (t * O.obj.map g.op s)) ≪≫
        Functor.associator (R J O d f) (R J O d g) (S J O d c₃ (t * O.obj.map g.op s)) ≪≫
        Functor.isoWhiskerLeft (R J O d f) (Functor.isoWhiskerLeft (R J O d g)
          (moduleScalarMul d.hom c₃ t (O.obj.map g.op s))) ≪≫
        Functor.isoWhiskerLeft (R J O d f) (Functor.associator (R J O d g)
          (S J O d c₃ (O.obj.map g.op s)) (S J O d c₃ t)).symm ≪≫
        Functor.isoWhiskerLeft (R J O d f)
          (Functor.isoWhiskerRight (scalarRestrictionIso d.hom g s).symm (S J O d c₃ t)) ≪≫
        Functor.isoWhiskerLeft (R J O d f)
          (Functor.associator (S J O d c₂ s) (R J O d g) (S J O d c₃ t)) ≪≫
        (Functor.associator (R J O d f) (S J O d c₂ s) (R J O d g ⋙ S J O d c₃ t)).symm).hom := by
  letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map d.hom)) c
  letI : ∀ c : C, SymmetricCategory (Q J O d c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map d.hom))) c
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (S J O d c s).Braided :=
    fun c s => scalarChosenBraided d.hom c s
  letI hsc : ∀ (c : C) (s : O.obj.obj (op c)), (S J O d c s).Monoidal :=
    fun c s => (scalarChosenBraided d.hom c s).toMonoidal
  letI : ∀ {U V : C} (g : V ⟶ U), (R J O d g).Monoidal :=
    fun g => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
        g.op.toLoc
  have hs := scalarChosenMonoidal (J := J) (O := O) d.hom
  intro E hE
  exact isMonoidal_scalarComp
    (hT := fun a => (hsc c₃ a).toLaxMonoidal)
    (R J O d (g ≫ f)) (R J O d f) (R J O d g) (S J O d c₂ s) (S J O d c₃ t)
    (S J O d c₃ (O.obj.map g.op s)) (fun u => S J O d c₃ u) h
    (show R J O d (g ≫ f) ≅ R J O d f ⋙ R J O d g from
        Cat.Hom.toNatIso ((abelianQuotientStack J _ _
          ((SheafOfModules.toSheaf O).map d.hom)).mapComp f.op.toLoc g.op.toLoc))
    (moduleScalarMul d.hom c₃ t (O.obj.map g.op s)) (scalarRestrictionIso d.hom g s)
    (scalarDiagram_isMonoidal_mapComp_qp J O d f g) (hs.2.1 c₃ t (O.obj.map g.op s)) (hs.2.2 g s) E hE

/-- The identity constraint of the scalar diagram is monoidal. -/
private theorem scalarDiagram_isMonoidal_id
    (U : LocallyDiscrete (Grothendieck (scalarMonoids O.obj))) :
    letI := (scalarDiagram J O d).monoidal U
    letI := scalarDiagramTransition J O d (𝟙 U)
    NatTrans.IsMonoidal (show ((scalarDiagram J O d).diagram.map (𝟙 U)).toFunctor ⟶
        𝟭 ((scalarDiagram J O d).diagram.obj U) from
      ((scalarDiagram J O d).diagram.mapId U).hom.toNatTrans) := by
  letI : ∀ c : C, MonoidalCategory ((abelianQuotientStack J _ _
      ((SheafOfModules.toSheaf O).map d.hom)).obj ⟨op c⟩) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map d.hom)) c
  letI : ∀ {c e : LocallyDiscrete Cᵒᵖ} (q : c ⟶ e), ((abelianQuotientStack J _ _
      ((SheafOfModules.toSheaf O).map d.hom)).map q).toFunctor.Monoidal :=
    fun q => Classical.choose ((Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d.hom))))).2 q.as.unop)
  letI : ∀ (c : C), ((𝟙 ((abelianQuotientStack J _ _
      ((SheafOfModules.toSheaf O).map d.hom)).obj ⟨op c⟩) :)).toFunctor.Monoidal :=
    fun c => inferInstanceAs (𝟭 ((abelianQuotientStack J _ _
      ((SheafOfModules.toSheaf O).map d.hom)).obj ⟨op c⟩)).Monoidal
  letI : ∀ {a b e : LocallyDiscrete Cᵒᵖ} (q : a ⟶ b) (r : b ⟶ e),
      ((abelianQuotientStack J _ _ ((SheafOfModules.toSheaf O).map d.hom)).map q ≫
        (abelianQuotientStack J _ _
          ((SheafOfModules.toSheaf O).map d.hom)).map r).toFunctor.Monoidal :=
    fun q r => inferInstanceAs (((abelianQuotientStack J _ _
        ((SheafOfModules.toSheaf O).map d.hom)).map q).toFunctor ⋙
      ((abelianQuotientStack J _ _
        ((SheafOfModules.toSheaf O).map d.hom)).map r).toFunctor).Monoidal
  letI : ∀ (c : C) (s : O.obj.obj (op c)), ((moduleScalarAction J O d).scal c s).Monoidal :=
    fun c s => (scalarChosenBraided d.hom c s).toMonoidal
  letI : ∀ {X Y : scalarActionGroth O.obj} (F : X ⟶ Y), (scalarActionT O.obj _
      (moduleScalarAction J O d) F).Monoidal :=
    fun F => scalarDiagramTransition J O d F.toLoc
  have hq := quotientRestriction_coherence_monoidal J ((SheafOfModules.toSheaf O).map d.hom)
  have hs := scalarChosenMonoidal (J := J) (O := O) d.hom
  let c : C := U.as.base.unop
  change NatTrans.IsMonoidal
    (Functor.whiskerRight (Cat.Hom.toNatIso ((abelianQuotientStack J _ _
        ((SheafOfModules.toSheaf O).map d.hom)).mapId ⟨op c⟩)).hom
        ((moduleScalarAction J O d).scal c 1) ≫
      (Functor.leftUnitor ((moduleScalarAction J O d).scal c 1)).hom ≫
        ((moduleScalarAction J O d).one c).hom)
  have h1 : NatTrans.IsMonoidal (Cat.Hom.toNatIso ((abelianQuotientStack J _ _
      ((SheafOfModules.toSheaf O).map d.hom)).mapId ⟨op c⟩)).hom := hq.1 c
  have h2 : NatTrans.IsMonoidal ((moduleScalarAction J O d).one c).hom := hs.1 c
  infer_instance

/-- The composition constraint of the scalar diagram is monoidal. -/
private theorem scalarDiagram_isMonoidal_tcomp
    {U V W : LocallyDiscrete (Grothendieck (scalarMonoids O.obj))} (f : U ⟶ V) (g : V ⟶ W) :
    letI := (scalarDiagram J O d).monoidal U
    letI := (scalarDiagram J O d).monoidal V
    letI := (scalarDiagram J O d).monoidal W
    letI := scalarDiagramTransition J O d f
    letI := scalarDiagramTransition J O d g
    letI := scalarDiagramTransition J O d (f ≫ g)
    NatTrans.IsMonoidal (show ((scalarDiagram J O d).diagram.map (f ≫ g)).toFunctor ⟶
        ((scalarDiagram J O d).diagram.map f).toFunctor ⋙
          ((scalarDiagram J O d).diagram.map g).toFunctor from
      ((scalarDiagram J O d).diagram.mapComp f g).hom.toNatTrans) := by
  exact scalarDiagram_isMonoidal_comp J O d f.as.base.unop g.as.base.unop f.as.fiber
    g.as.fiber _ (scalarAction_fiber_comp O.obj f.as g.as)
    (eqToIso (congrArg (fun u => R J O d (g.as.base.unop ≫ f.as.base.unop) ⋙
      S J O d W.as.base.unop u) (scalarAction_fiber_comp O.obj f.as g.as)))
    (eqToIso.hom _)

/-- The identity and composition constraints of the scalar diagram are monoidal. -/
theorem scalarDiagram_monoidalCoherences :
    (scalarDiagram J O d).MonoidalCoherences (scalarDiagramTransition J O d) :=
  ⟨scalarDiagram_isMonoidal_id J O d, fun f g => scalarDiagram_isMonoidal_tcomp J O d f g⟩

end HodgeAtoms.Stack
