module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.picard_stack_additive_morphism

public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.family_res
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_family

public section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe v u v' u' w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  (LP : StructureSheafLinearPicardStack J O P)
  (LQ : StructureSheafLinearPicardStack J O Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

set_option quotPrecheck false

local notation "F₀(" c ")" => (F.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "rP(" f ")" => (P.map (f).op.toLoc).toFunctor
local notation "rQ(" f ")" => (Q.map (f).op.toLoc).toFunctor
local notation "rF(" f ")" => (F.toStrongTrans.naturality (f).op.toLoc).hom.toNatTrans

open TauCeti.SheafOfModules (ringCatSheaf)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (N : SheafOfModules.{w} (ringCatSheaf O))
  (x : ∀ U : C, N.val.obj (op U) → P.obj ⟨op U⟩)
  (ρ : ∀ {U V : C} (f : V ⟶ U) (b : N.val.obj (op U)) (b' : N.val.obj (op V)),
    b' = N.val.map f.op b → (x V b' ⟶ (P.map f.op.toLoc).toFunctor.obj (x U b)))

set_option autoImplicit false

/-- Transport a section-labelled scalar family through a scalar-compatible
Picard morphism using its specified comparison and monoidal unit. -/
noncomputable def ChartScalarFamily.map (K : PicardStackScalarCompatibility LP LQ F)
    (D : ChartScalarFamily LP N x @ρ) :
    ChartScalarFamily LQ N (fun U b => F₀(U).obj (x U b))
      (fun {_ V} f b b' hb => F₀(V).map (ρ f b b' hb) ≫ rF(f).app _) where
  scale U s b c h := ((K.scalarIso U s).app (x U b)).symm ≪≫ F₀(U).mapIso (D.scale U s b c h)
  origin U := by
    letI := LP.monoidal U
    letI := LQ.monoidal U
    letI := LP.symmetric U
    letI := LQ.symmetric U
    letI := F.braided ⟨op U⟩
    exact F₀(U).mapIso (D.origin U) ≪≫ (Functor.Monoidal.εIso F₀(U)).symm
  zero U b h := by
    let := LP.monoidal U
    let := LQ.monoidal U
    let := LP.symmetric U
    let := LQ.symmetric U
    let := F.braided ⟨op U⟩
    change ((K.scalarIso U 0).inv.app (x U b) ≫ F₀(U).map (D.scale U 0 b 0 h).hom) ≫
      F₀(U).map (D.origin U).hom ≫ Functor.OplaxMonoidal.η F₀(U) = _
    rw [Category.assoc, ← Category.assoc (F₀(U).map _), ← Functor.map_comp]
    have hz := D.zero U b h
    rw [hz,
      ← K.zero, Iso.inv_hom_id_app_assoc]
  mul U s t b c d h k l := by
    let i := D.scale U t b c h
    let j := D.scale U s c d k
    change (K.scalarIso U (s * t)).inv.app (x U b) ≫ F₀(U).map (D.scale U (s * t) b d l).hom =
      _ ≫ (LQ.scalar U s).map ((K.scalarIso U t).inv.app (x U b) ≫ F₀(U).map i.hom) ≫
        (K.scalarIso U s).inv.app (x U c) ≫ F₀(U).map j.hom
    apply (cancel_epi ((K.scalarIso U (s * t)).hom.app (x U b))).mp
    have hn := (K.scalarIso U s).inv.naturality i.hom
    change (LQ.scalar U s).map (F₀(U).map i.hom) ≫ (K.scalarIso U s).inv.app (x U c) =
      (K.scalarIso U s).inv.app _ ≫ F₀(U).map ((LP.scalar U s).map i.hom) at hn
    rw [Iso.hom_inv_id_app_assoc, ← Category.assoc, K.mul]
    have hm := D.mul U s t b c d h k l
    rw [hm]
    simp only [Functor.map_comp, Category.assoc]
    have hi := ((LQ.scalar U s).mapIso ((K.scalarIso U t).app (x U b))).hom_inv_id
    change (LQ.scalar U s).map ((K.scalarIso U t).hom.app (x U b)) ≫
        (LQ.scalar U s).map ((K.scalarIso U t).inv.app (x U b)) =
        𝟙 ((LQ.scalar U s).obj (F₀(U).obj ((LP.scalar U t).obj (x U b)))) at hi
    rw [← Category.assoc ((LQ.scalar U s).map _), hi, Category.id_comp,
      ← Category.assoc ((LQ.scalar U s).map _), hn, Category.assoc, Iso.hom_inv_id_app_assoc]
  restrict f s b c b' c' hb hc h h' :=
    chartScalar_map_res LP LQ F K f s _ _ _ _ _ _ _ _ (D.restrict f s b c b' c' hb hc h h')

end HodgeAtoms.Stack
