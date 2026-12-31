module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private noncomputable def pointsToScheme {F : SchemePresheaf.{u}} {V : Scheme.{u}}
    (q : F ⟶ yoneda.obj V) : Points F → V :=
  Points.lift
    (fun a : FieldPoint F =>
      let φ : a.S ⟶ V := q.app (op a.S) a.x
      φ (Classical.choice (isSpecOfField_subsingleton a.isSpecOfField).2))
    (fun a b h => by
      obtain ⟨L, hL, i, j, hij⟩ := h
      obtain ⟨_, ⟨l₀⟩⟩ := isSpecOfField_subsingleton hL
      have hSubA := (isSpecOfField_subsingleton a.isSpecOfField).1
      have hSubB := (isSpecOfField_subsingleton b.isSpecOfField).1
      let φA : a.S ⟶ V := q.app (op a.S) a.x
      let φB : b.S ⟶ V := q.app (op b.S) b.x
      have hnatA : i ≫ φA = q.app (op L) (F.map i.op a.x) :=
        (NatTrans.naturality_apply q i.op a.x).symm
      have hnatB : j ≫ φB = q.app (op L) (F.map j.op b.x) :=
        (NatTrans.naturality_apply q j.op b.x).symm
      have hcomp : i ≫ φA = j ≫ φB :=
        hnatA.trans ((congrArg (q.app (op L)) hij).trans hnatB.symm)
      have h1 : φA (i l₀) = φB (j l₀) :=
        congrArg (fun φ : L ⟶ V => φ l₀) hcomp
      change φA _ = φB _
      rw [hSubA.elim (Classical.choice _) (i l₀), hSubB.elim (Classical.choice _) (j l₀)]
      exact h1)

private theorem continuous_pointsToScheme {F : SchemePresheaf.{u}} {V : Scheme.{u}}
    (q : F ⟶ yoneda.obj V) : Continuous (pointsToScheme q) := by
  refine continuous_iSup_dom.mpr fun S =>
    continuous_iSup_dom.mpr fun u => continuous_coinduced_dom.mpr ?_
  have hEq : (pointsToScheme q ∘ fun y : S => Points.map u (schemePoint S y)) =
      ⇑(yoneda.preimage (u ≫ q)) := by
    funext y
    let φ : Spec (S.residueField y) ⟶ V :=
      q.app (op (Spec (S.residueField y)))
        (u.app (op (Spec (S.residueField y))) (S.fromSpecResidueField y))
    have hnat : φ = S.fromSpecResidueField y ≫ yoneda.preimage (u ≫ q) := by
      have h1 := yoneda.map_preimage (u ≫ q)
      exact congrFun (congrArg (fun ψ : yoneda.obj S ⟶ yoneda.obj V =>
        (ψ.app (op (Spec (S.residueField y))) : (Spec (S.residueField y) ⟶ S) → _)) h1.symm)
        (S.fromSpecResidueField y)
    have hpt : (S.fromSpecResidueField y)
        (Classical.choice (isSpecOfField_subsingleton
          ⟨S.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩).2) = y :=
      Scheme.fromSpecResidueField_apply y _
    have hstep : pointsToScheme q (Points.map u (schemePoint S y)) =
        φ (Classical.choice (isSpecOfField_subsingleton
          ⟨S.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩).2) := by
      simp only [pointsToScheme, schemePoint, Points.map_mk, Points.lift_mk]
      rfl
    change pointsToScheme q (Points.map u (schemePoint S y)) = (yoneda.preimage (u ≫ q)) y
    rw [hstep, hnat]
    exact congrArg (yoneda.preimage (u ≫ q)) hpt
  rw [hEq]
  exact (yoneda.preimage (u ≫ q)).continuous

private theorem stackPoints_eq_implies_rel {F : StackInGroupoids.{u}}
    {a b : StackFieldPoint F.toSchPseudofunctor}
    (h : Quot.mk (fun a b : StackFieldPoint F.toSchPseudofunctor =>
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((F.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (F.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)) a = Quot.mk _ b) :
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
      Nonempty ((F.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
        (F.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
  have heqv := Quot.eq.mp h
  clear h
  induction heqv with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨x.S, x.isSpecOfField, 𝟙 x.S, 𝟙 x.S, ⟨Iso.refl _⟩⟩
  | symm x y _ ih =>
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
    exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
  | trans x y z _ _ ih1 ih2 =>
    exact StackPoints.rel_trans ih1 ih2

private theorem stackOver_str_eq_of_iso {B : Scheme.{u}} (X : StackOver B) {T : Scheme.{u}}
    {x y : X.X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
    X.str x = X.str y :=
  hom_eq (yoneda.obj B) ((X.toBase.app (.mk (op T))).toFunctor.map e.hom)

private theorem stackOver_str_naturality {B : Scheme.{u}} (X : StackOver B) {S T : Scheme.{u}}
    (k : S ⟶ T) (x : X.X.toSchPseudofunctor.obj (.mk (op T))) :
    X.str ((X.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) = k ≫ X.str x :=
  hom_eq (yoneda.obj B) ((Cat.Hom.toNatIso (X.toBase.naturality k.op.toLoc)).hom.app x)

/-- A generic point of an etale surjective atlas of an integral closed substack maps to the
generic point of its point space. -/
@[blueprint "dm_stack_integral_points_generic.atlas_generic_point"]
theorem integralClosedSubstack_atlas_genericPoint {B : Scheme.{u}} {X : StackOver B}
    (Z : IntegralClosedSubstack X) (U : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack U) Z.W.toStack)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ (z : U) (C : Set U),
      C ∈ irreducibleComponents U ∧ IsGenericPoint z C ∧
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U p z) Set.univ := by
  classical
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points Z.W.toStack) := Z.irreducible
  -- Build a SmoothAtlas from the étale surjective atlas `p`.
  have hSm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨hEt.1, hEt.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hEt.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let A : SmoothAtlas Z.W.toStack.toSchPseudofunctor := ⟨U, p, hSm, hSurj⟩
  let φ : U → dmFiniteTypeProperStacks.points Z.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U p
  have hφ_cont : Continuous φ := smoothAtlas_pointOfScheme_continuous Z.W.toStack A
  have hφ_open : IsOpenMap φ := smoothAtlas_pointOfScheme_isOpenMap Z.W.toStack A
  have hφ_surj : Function.Surjective φ := smoothAtlas_pointOfScheme_surjective Z.W.toStack A
  -- Pick a nonempty affine open `V ⊆ U` lying over an affine open `B₀ ⊆ B`.
  let ι : StackInGroupoids.Hom Z.W.toStack X.X := (ClosedSubstack.inclusionOver X Z.W).left
  let pX : StackInGroupoids.Hom (schemeStack U) X.X := p.vcomp ι
  let fU : U ⟶ B := X.str ((pX.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  obtain ⟨y_init⟩ := Z.irreducible.toNonempty
  obtain ⟨u_init, _⟩ := hφ_surj y_init
  obtain ⟨_, ⟨B₀_open, hB₀_aff, rfl⟩, hB₀_mem, _⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (fU u_init)) isOpen_univ
  let B₀ : B.affineOpens := ⟨B₀_open, hB₀_aff⟩
  obtain ⟨_, ⟨V_open, hV_aff, rfl⟩, hV_mem, hV_sub⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open hB₀_mem (fU.continuous.isOpen_preimage _ B₀.1.isOpen)
  let V : U.affineOpens := ⟨V_open, hV_aff⟩
  have hV_le : Set.range (V.1.ι ≫ fU) ⊆ Set.range B₀.1.ι := by
    rintro b ⟨v, rfl⟩
    exact ⟨⟨fU (V.1.ι v), hV_sub v.2⟩, rfl⟩
  let fV : V.1.toScheme ⟶ B₀.1.toScheme := IsOpenImmersion.lift B₀.1.ι (V.1.ι ≫ fU) hV_le
  have hfV_comp : fV ≫ B₀.1.ι = V.1.ι ≫ fU := IsOpenImmersion.lift_fac B₀.1.ι (V.1.ι ≫ fU) hV_le
  -- Separatedness of `X` over `B` gives a quasi-compact `Isom` space over `T = V ×_{B₀} V`.
  let T : Scheme.{u} := pullback fV fV
  let a : StackInGroupoids.Hom (schemeStack T) X.X :=
    (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (pullback.fst fV fV ≫ V.1.ι))).vcomp pX
  let b : StackInGroupoids.Hom (schemeStack T) X.X :=
    (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (pullback.snd fV fV ≫ V.1.ι))).vcomp pX
  have hstr_eq_map : ∀ {S : Scheme.{u}} (k : S ⟶ U),
      X.str ((((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map k)).vcomp pX).app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) = k ≫ fU := by
    intro S k
    have hnat := (Cat.Hom.toNatIso (pX.naturality k.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    have hobj : ((X.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
          ((pX.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)) ≅
        (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map k)).vcomp pX).app (.mk (op S))).toFunctor.obj
          ⟨⟨𝟙 S⟩⟩ := by
      refine hnat.symm ≪≫ (pX.app (.mk (op S))).toFunctor.mapIso ?_
      exact eqToIso (congrArg (fun m : S ⟶ U => (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩))
        ((Category.comp_id k).trans (Category.id_comp k).symm))
    have h1 := stackOver_str_eq_of_iso X hobj
    have h2 := stackOver_str_naturality X k ((pX.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)
    exact h1.symm.trans h2
  have hstr : X.str ((a.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) =
      X.str ((b.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := by
    rw [hstr_eq_map, hstr_eq_map, Category.assoc, Category.assoc, ← hfV_comp,
      ← Category.assoc, ← Category.assoc, pullback.condition]
  obtain ⟨R, -⟩ := (Z.isSeparated.1.diagonal T a).2.2 T b
  have hQC : IsQuasiCompactHom R.isomToBase := (Z.isSeparated.2 T a b hstr R).2.1.1
  -- Show that for every nonempty affine open `D ⊆ V`, the saturation `S D ⊆ V` is compact & open.
  let Sat (D : V.1.toScheme.affineOpens) : Set V.1.toScheme :=
    V.1.ι ⁻¹' (φ ⁻¹' (φ '' (V.1.ι '' (D.1 : Set V.1.toScheme))))
  have hSat_open : ∀ D : V.1.toScheme.affineOpens, IsOpen (Sat D) := fun D =>
    (hφ_cont.comp V.1.ι.continuous).isOpen_preimage _
      (hφ_open _ (V.1.ι.isOpenEmbedding.isOpenMap _ D.1.isOpen))
  have hSat_compact : ∀ D : V.1.toScheme.affineOpens, IsCompact (Sat D) := by
    intro D
    let Q : Scheme.{u} := pullback fV (D.1.ι ≫ fV)
    have : IsAffine V.1.toScheme := V.2
    have : IsAffine B₀.1.toScheme := B₀.2
    have : IsAffine D.1.toScheme := D.2
    have : IsAffine Q := inferInstance
    let sD : Q ⟶ T :=
      pullback.map fV (D.1.ι ≫ fV) fV fV (𝟙 V.1.toScheme) D.1.ι (𝟙 B₀.1.toScheme)
        (by simp) (by simp)
    have : CompactSpace (Points (pullback R.isomToBase (yoneda.map sD))) :=
      hQC Q inferInstance sD
    let qD : pullback R.isomToBase (yoneda.map sD) ⟶ yoneda.obj V.1.toScheme :=
      pullback.snd R.isomToBase (yoneda.map sD) ≫ yoneda.map (pullback.fst fV (D.1.ι ≫ fV))
    have hRangeEq : Set.range (pointsToScheme qD) = Sat D := by
      ext v₁
      constructor
      · rintro ⟨pt, rfl⟩
        obtain ⟨⟨S, hS, z⟩, rfl⟩ := Points.exists_rep pt
        let s₀ : S := Classical.choice (isSpecOfField_subsingleton hS).2
        let zI : R.isomSpace.obj (op S) := (pullback.fst R.isomToBase (yoneda.map sD)).app (op S) z
        let zQ : S ⟶ Q := (pullback.snd R.isomToBase (yoneda.map sD)).app (op S) z
        let zR : R.space.obj (op S) := (equalizer.ι R.toSource R.toBase).app (op S) zI
        have hzEq : R.toSource.app (op S) zR = R.toBase.app (op S) zR :=
          congrArg (fun ψ : R.isomSpace ⟶ yoneda.obj T => ψ.app (op S) zI)
            (equalizer.condition R.toSource R.toBase)
        have hzPB : R.toBase.app (op S) zR = zQ ≫ sD :=
          congrArg (fun ψ : pullback R.isomToBase (yoneda.map sD) ⟶ yoneda.obj T => ψ.app (op S) z)
            (pullback.condition (f := R.isomToBase) (g := yoneda.map sD))
        let obj := (R.equiv (op S)).obj ⟨⟨zR⟩⟩
        have hfst_eq : obj.fst.down.as = zQ ≫ sD := hzEq.trans hzPB
        have hsnd_eq : obj.snd.down.as = zQ ≫ sD := hzPB
        let k₁ : S ⟶ V.1.toScheme := zQ ≫ pullback.fst fV (D.1.ι ≫ fV)
        let k₂ : S ⟶ D.1.toScheme := zQ ≫ pullback.snd fV (D.1.ι ≫ fV)
        have hfst_V : obj.fst.down.as ≫ pullback.fst fV fV ≫ V.1.ι = k₁ ≫ V.1.ι := by
          rw [hfst_eq, Category.assoc, ← Category.assoc sD, pullback.lift_fst, Category.comp_id,
            ← Category.assoc]
        have hsnd_V : obj.snd.down.as ≫ pullback.snd fV fV ≫ V.1.ι = k₂ ≫ D.1.ι ≫ V.1.ι := by
          rw [hsnd_eq, Category.assoc, ← Category.assoc sD, pullback.lift_snd, Category.assoc,
            ← Category.assoc]
        -- Build an isomorphism in `X.X(S)` between the pullbacks of `pX` along `k₁ ≫ V.1.ι` and `k₂ ≫ D.1.ι ≫ V.1.ι`.
        have heX : (X.X.toSchPseudofunctor.map (k₁ ≫ V.1.ι).op.toLoc).toFunctor.obj
              ((pX.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩) ≅
            (X.X.toSchPseudofunctor.map (k₂ ≫ D.1.ι ≫ V.1.ι).op.toLoc).toFunctor.obj
              ((pX.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
          have hA : (a.app (.mk (op S))).toFunctor.obj obj.fst ≅
              (X.X.toSchPseudofunctor.map (k₁ ≫ V.1.ι).op.toLoc).toFunctor.obj
                ((pX.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
            have hnat := (Cat.Hom.toNatIso (pX.naturality (k₁ ≫ V.1.ι).op.toLoc)).app
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
            refine ((pX.app (.mk (op S))).toFunctor.mapIso ?_) ≪≫ hnat
            exact eqToIso (congrArg (fun m : S ⟶ U => (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩))
              (hfst_V.trans (Category.comp_id _).symm))
          have hB : (b.app (.mk (op S))).toFunctor.obj obj.snd ≅
              (X.X.toSchPseudofunctor.map (k₂ ≫ D.1.ι ≫ V.1.ι).op.toLoc).toFunctor.obj
                ((pX.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
            have hnat := (Cat.Hom.toNatIso (pX.naturality (k₂ ≫ D.1.ι ≫ V.1.ι).op.toLoc)).app
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
            refine ((pX.app (.mk (op S))).toFunctor.mapIso ?_) ≪≫ hnat
            exact eqToIso (congrArg (fun m : S ⟶ U => (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨m⟩⟩))
              (hsnd_V.trans (Category.comp_id _).symm))
          exact hA.symm ≪≫ obj.iso ≪≫ hB
        -- Show `Z.W.pointsMap (φ (V.1.ι (k₁ s₀))) = Z.W.pointsMap (φ (V.1.ι (D.1.ι (k₂ s₀))))`.
        have hptsX : StackPoints.ofScheme pX (V.1.ι (k₁ s₀)) =
            StackPoints.ofScheme pX (V.1.ι (D.1.ι (k₂ s₀))) := by
          let m₁ : S ⟶ U := k₁ ≫ V.1.ι
          let m₂ : S ⟶ U := k₂ ≫ D.1.ι ≫ V.1.ι
          let L : Scheme.{u} := Spec (S.residueField s₀)
          have hL : IsSpecOfField L := ⟨S.residueField s₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
          let gL : L ⟶ S := S.fromSpecResidueField s₀
          let j₁ : L ⟶ Spec (U.residueField (m₁ s₀)) := Spec.map (m₁.residueFieldMap s₀)
          let j₂ : L ⟶ Spec (U.residueField (m₂ s₀)) := Spec.map (m₂.residueFieldMap s₀)
          have hj₁ : j₁ ≫ U.fromSpecResidueField (m₁ s₀) = gL ≫ m₁ :=
            m₁.SpecMap_residueFieldMap_fromSpecResidueField s₀
          have hj₂ : j₂ ≫ U.fromSpecResidueField (m₂ s₀) = gL ≫ m₂ :=
            m₂.SpecMap_residueFieldMap_fromSpecResidueField s₀
          let xU := (pX.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩
          rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj, StackPoints.ofObj]
          refine Quot.sound ⟨L, hL, j₁, j₂, ⟨?_⟩⟩
          let e1 : (X.X.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj
                ((X.X.toSchPseudofunctor.map (U.fromSpecResidueField (m₁ s₀)).op.toLoc).toFunctor.obj xU) ≅
              (X.X.toSchPseudofunctor.map (j₁ ≫ U.fromSpecResidueField (m₁ s₀)).op.toLoc).toFunctor.obj xU :=
            (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp (U.fromSpecResidueField (m₁ s₀)).op.toLoc
              j₁.op.toLoc)).symm.app xU
          let e1' : (X.X.toSchPseudofunctor.map (j₁ ≫ U.fromSpecResidueField (m₁ s₀)).op.toLoc).toFunctor.obj xU ≅
              (X.X.toSchPseudofunctor.map (gL ≫ m₁).op.toLoc).toFunctor.obj xU :=
            eqToIso (by rw [hj₁])
          let e1'' : (X.X.toSchPseudofunctor.map (gL ≫ m₁).op.toLoc).toFunctor.obj xU ≅
              (X.X.toSchPseudofunctor.map gL.op.toLoc).toFunctor.obj
                ((X.X.toSchPseudofunctor.map m₁.op.toLoc).toFunctor.obj xU) :=
            (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp m₁.op.toLoc gL.op.toLoc)).app xU
          let eMid : (X.X.toSchPseudofunctor.map gL.op.toLoc).toFunctor.obj
                ((X.X.toSchPseudofunctor.map m₁.op.toLoc).toFunctor.obj xU) ≅
              (X.X.toSchPseudofunctor.map gL.op.toLoc).toFunctor.obj
                ((X.X.toSchPseudofunctor.map m₂.op.toLoc).toFunctor.obj xU) :=
            (X.X.toSchPseudofunctor.map gL.op.toLoc).toFunctor.mapIso heX
          let e2'' : (X.X.toSchPseudofunctor.map gL.op.toLoc).toFunctor.obj
                ((X.X.toSchPseudofunctor.map m₂.op.toLoc).toFunctor.obj xU) ≅
              (X.X.toSchPseudofunctor.map (gL ≫ m₂).op.toLoc).toFunctor.obj xU :=
            (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp m₂.op.toLoc gL.op.toLoc)).symm.app xU
          let e2' : (X.X.toSchPseudofunctor.map (gL ≫ m₂).op.toLoc).toFunctor.obj xU ≅
              (X.X.toSchPseudofunctor.map (j₂ ≫ U.fromSpecResidueField (m₂ s₀)).op.toLoc).toFunctor.obj xU :=
            eqToIso (by rw [hj₂])
          let e2 : (X.X.toSchPseudofunctor.map (j₂ ≫ U.fromSpecResidueField (m₂ s₀)).op.toLoc).toFunctor.obj xU ≅
              (X.X.toSchPseudofunctor.map j₂.op.toLoc).toFunctor.obj
                ((X.X.toSchPseudofunctor.map (U.fromSpecResidueField (m₂ s₀)).op.toLoc).toFunctor.obj xU) :=
            (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp (U.fromSpecResidueField (m₂ s₀)).op.toLoc
              j₂.op.toLoc)).app xU
          exact e1 ≪≫ e1' ≪≫ e1'' ≪≫ eMid ≪≫ e2'' ≪≫ e2' ≪≫ e2
        have hptsW : φ (V.1.ι (k₁ s₀)) = φ (V.1.ι (D.1.ι (k₂ s₀))) := by
          apply Z.W.pointsMap_injective
          exact hptsX
        have hqD_k1 : pointsToScheme qD (Points.mk { S := S, isSpecOfField := hS, x := z }) = k₁ s₀ := by
          simp only [pointsToScheme, Points.lift_mk]
          rfl
        rw [hqD_k1]
        refine ⟨V.1.ι (D.1.ι (k₂ s₀)), ⟨D.1.ι (k₂ s₀), (k₂ s₀).2, rfl⟩, ?_⟩
        exact hptsW.symm
      · rintro ⟨_, ⟨v₂, hv₂D, rfl⟩, hφ_eq⟩
        -- `φ (V.1.ι v₂) = φ (V.1.ι v₁)`, lift to a common field point `L` of `pullback R.isomToBase sD`.
        let u₁ : U := V.1.ι v₁
        let u₂ : U := V.1.ι v₂
        have hφ_eq' : StackPoints.ofScheme p u₁ = StackPoints.ofScheme p u₂ := hφ_eq.symm
        rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj, StackPoints.ofObj] at hφ_eq'
        obtain ⟨L, hL, i, j, ⟨eW⟩⟩ := stackPoints_eq_implies_rel hφ_eq'
        let c₁ : L ⟶ U := i ≫ U.fromSpecResidueField u₁
        let c₂ : L ⟶ U := j ≫ U.fromSpecResidueField u₂
        have hc₁_range : Set.range c₁ ⊆ Set.range V.1.ι := by
          rintro x ⟨l, rfl⟩
          have hmem : U.fromSpecResidueField u₁ (i l) = u₁ := Scheme.fromSpecResidueField_apply u₁ (i l)
          refine ⟨v₁, ?_⟩
          exact hmem.symm
        have hc₂_range : Set.range c₂ ⊆ Set.range V.1.ι := by
          rintro x ⟨l, rfl⟩
          have hmem : U.fromSpecResidueField u₂ (j l) = u₂ := Scheme.fromSpecResidueField_apply u₂ (j l)
          refine ⟨v₂, ?_⟩
          exact hmem.symm
        let g₁ : L ⟶ V.1.toScheme := IsOpenImmersion.lift V.1.ι c₁ hc₁_range
        let g₂V : L ⟶ V.1.toScheme := IsOpenImmersion.lift V.1.ι c₂ hc₂_range
        have hg₁_fac : g₁ ≫ V.1.ι = c₁ := IsOpenImmersion.lift_fac V.1.ι c₁ hc₁_range
        have hg₂V_fac : g₂V ≫ V.1.ι = c₂ := IsOpenImmersion.lift_fac V.1.ι c₂ hc₂_range
        have hg₂_range : Set.range g₂V ⊆ Set.range D.1.ι := by
          rintro x ⟨l, rfl⟩
          have h1 : V.1.ι (g₂V l) = u₂ := by
            have := congrFun (congrArg (fun φ : L ⟶ U => (φ : L → U)) hg₂V_fac) l
            exact this.trans (Scheme.fromSpecResidueField_apply u₂ (j l))
          have h2 : g₂V l = v₂ := V.1.ι.isOpenEmbedding.injective h1
          exact ⟨⟨v₂, hv₂D⟩, h2.symm⟩
        let g₂ : L ⟶ D.1.toScheme := IsOpenImmersion.lift D.1.ι g₂V hg₂_range
        have hg₂_fac : g₂ ≫ D.1.ι = g₂V := IsOpenImmersion.lift_fac D.1.ι g₂V hg₂_range
        -- Map `eW` along `ι : Z.W.toStack ⟶ X.X` to get an isomorphism in `X.X(L)`.
        let xW := (p.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩
        let eX_raw : (X.X.toSchPseudofunctor.map c₁.op.toLoc).toFunctor.obj ((ι.app (.mk (op U))).toFunctor.obj xW) ≅
            (X.X.toSchPseudofunctor.map c₂.op.toLoc).toFunctor.obj ((ι.app (.mk (op U))).toFunctor.obj xW) := by
          have hi_nat := (Cat.Hom.toNatIso (ι.naturality (U.fromSpecResidueField u₁).op.toLoc)).app xW
          have hj_nat := (Cat.Hom.toNatIso (ι.naturality (U.fromSpecResidueField u₂).op.toLoc)).app xW
          have hci := (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp (U.fromSpecResidueField u₁).op.toLoc i.op.toLoc)).app
            ((ι.app (.mk (op U))).toFunctor.obj xW)
          have hcj := (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp (U.fromSpecResidueField u₂).op.toLoc j.op.toLoc)).app
            ((ι.app (.mk (op U))).toFunctor.obj xW)
          have hιi := (Cat.Hom.toNatIso (ι.naturality i.op.toLoc)).app
            ((Z.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField u₁).op.toLoc).toFunctor.obj xW)
          have hιj := (Cat.Hom.toNatIso (ι.naturality j.op.toLoc)).app
            ((Z.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField u₂).op.toLoc).toFunctor.obj xW)
          exact hci ≪≫ (X.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso hi_nat.symm ≪≫
            hιi.symm ≪≫ (ι.app (.mk (op L))).toFunctor.mapIso eW ≪≫ hιj ≪≫
            (X.X.toSchPseudofunctor.map j.op.toLoc).toFunctor.mapIso hj_nat ≪≫ hcj.symm
        -- Since `eX_raw` is an iso in `X.X(L)`, the base maps `g₁ ≫ fV` and `g₂ ≫ D.1.ι ≫ fV` agree.
        have hbase_eq : g₁ ≫ fV = g₂ ≫ D.1.ι ≫ fV := by
          have hB_eq : c₁ ≫ fU = c₂ ≫ fU := by
            have h1 := stackOver_str_naturality X c₁ ((ι.app (.mk (op U))).toFunctor.obj xW)
            have h2 := stackOver_str_naturality X c₂ ((ι.app (.mk (op U))).toFunctor.obj xW)
            have h3 := stackOver_str_eq_of_iso X eX_raw
            exact h1.symm.trans (h3.trans h2)
          have hB_eq' : (g₁ ≫ fV) ≫ B₀.1.ι = (g₂ ≫ D.1.ι ≫ fV) ≫ B₀.1.ι := by
            rw [Category.assoc, Category.assoc, Category.assoc, hfV_comp,
              ← Category.assoc g₁, hg₁_fac, ← Category.assoc g₂, hg₂_fac,
              ← Category.assoc g₂V, hg₂V_fac]
            exact hB_eq
          exact (cancel_mono B₀.1.ι).mp hB_eq'
        let gQ : L ⟶ Q := pullback.lift g₁ g₂ hbase_eq
        let gT : L ⟶ T := gQ ≫ sD
        have hgT_fst : gT ≫ pullback.fst fV fV ≫ V.1.ι = c₁ := by
          rw [Category.assoc, ← Category.assoc sD, pullback.lift_fst, Category.comp_id,
            ← Category.assoc gQ, pullback.lift_fst, hg₁_fac]
        have hgT_snd : gT ≫ pullback.snd fV fV ≫ V.1.ι = c₂ := by
          rw [Category.assoc, ← Category.assoc sD, pullback.lift_snd, Category.assoc,
            ← Category.assoc gQ, pullback.lift_snd, ← Category.assoc g₂, hg₂_fac, hg₂V_fac]
        -- Construct an object of `CategoricalPullback (a.app L) (b.app L)` with both projections `gT`.
        let eAB : (a.app (.mk (op L))).toFunctor.obj ⟨⟨gT⟩⟩ ≅
            (b.app (.mk (op L))).toFunctor.obj ⟨⟨gT⟩⟩ := by
          have hA : (a.app (.mk (op L))).toFunctor.obj ⟨⟨gT⟩⟩ ≅
              (X.X.toSchPseudofunctor.map c₁.op.toLoc).toFunctor.obj
                ((pX.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
            have hnat := (Cat.Hom.toNatIso (pX.naturality c₁.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
            refine ((pX.app (.mk (op L))).toFunctor.mapIso ?_) ≪≫ hnat
            exact eqToIso (congrArg (fun m : L ⟶ U => (show ULift.{u + 1} (Discrete (L ⟶ U)) from ⟨⟨m⟩⟩))
              (hgT_fst.trans (Category.comp_id _).symm))
          have hB : (b.app (.mk (op L))).toFunctor.obj ⟨⟨gT⟩⟩ ≅
              (X.X.toSchPseudofunctor.map c₂.op.toLoc).toFunctor.obj
                ((pX.app (.mk (op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
            have hnat := (Cat.Hom.toNatIso (pX.naturality c₂.op.toLoc)).app
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
            refine ((pX.app (.mk (op L))).toFunctor.mapIso ?_) ≪≫ hnat
            exact eqToIso (congrArg (fun m : L ⟶ U => (show ULift.{u + 1} (Discrete (L ⟶ U)) from ⟨⟨m⟩⟩))
              (hgT_snd.trans (Category.comp_id _).symm))
          exact hA ≪≫ eX_raw ≪≫ hB.symm
        let objPB : CategoricalPullback (a.app (.mk (op L))).toFunctor (b.app (.mk (op L))).toFunctor :=
          ⟨⟨⟨gT⟩⟩, ⟨⟨gT⟩⟩, eAB⟩
        have : (R.equiv (op L)).IsEquivalence := R.isEquivalence (op L)
        let rL_raw := (R.equiv (op L)).inv.obj objPB
        let rL : R.space.obj (op L) := rL_raw.down.as
        let counitIso := (R.equiv (op L)).asEquivalence.counitIso.app objPB
        have hrL_src : R.toSource.app (op L) rL = gT :=
          Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) counitIso.hom.fst
        have hrL_base : R.toBase.app (op L) rL = gT :=
          Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) counitIso.hom.snd
        -- Lift `rL` into `R.isomSpace = equalizer R.toSource R.toBase`.
        let eqL : yoneda.obj L ⟶ R.isomSpace :=
          equalizer.lift (yonedaEquiv.symm rL) (by
            apply yonedaEquiv.injective
            simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
            exact hrL_src.trans hrL_base.symm)
        have heqL_base : eqL ≫ R.isomToBase = yoneda.map gQ ≫ yoneda.map sD := by
          have h1 : eqL ≫ R.isomToBase = yonedaEquiv.symm rL ≫ R.toBase :=
            (Category.assoc eqL (equalizer.ι R.toSource R.toBase) R.toBase).symm.trans
              (congrArg (· ≫ R.toBase) (equalizer.lift_ι (yonedaEquiv.symm rL) _))
          refine h1.trans ?_
          apply yonedaEquiv.injective
          rw [← yoneda.map_comp]
          simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
          exact hrL_base
        let pbL : yoneda.obj L ⟶ pullback R.isomToBase (yoneda.map sD) :=
          pullback.lift eqL (yoneda.map gQ) heqL_base
        let pt : Points (pullback R.isomToBase (yoneda.map sD)) :=
          Points.mk ⟨L, hL, pbL.app (op L) (𝟙 L)⟩
        refine ⟨pt, ?_⟩
        let l₀ : L := Classical.choice (isSpecOfField_subsingleton hL).2
        have hqD_eval : qD.app (op L) (pbL.app (op L) (𝟙 L)) = g₁ := by
          have hpb_snd : (pullback.snd R.isomToBase (yoneda.map sD)).app (op L) (pbL.app (op L) (𝟙 L)) = gQ := by
            have h := congrArg (fun φ : yoneda.obj L ⟶ yoneda.obj Q => φ.app (op L) (𝟙 L))
              (pullback.lift_snd eqL (yoneda.map gQ) heqL_base)
            exact h.trans (Category.id_comp gQ)
          change (pullback.snd R.isomToBase (yoneda.map sD)).app (op L) (pbL.app (op L) (𝟙 L)) ≫
            pullback.fst fV (D.1.ι ≫ fV) = g₁
          rw [hpb_snd]
          exact pullback.lift_fst g₁ g₂ hbase_eq
        simp only [pt, pointsToScheme, Points.lift_mk]
        rw [hqD_eval]
        apply V.1.ι.isOpenEmbedding.injective
        have h1 := congrFun (congrArg (fun φ : L ⟶ U => (φ : L → U)) hg₁_fac) l₀
        exact h1.trans (Scheme.fromSpecResidueField_apply u₁ (i l₀))
    rw [← hRangeEq]
    exact isCompact_range (continuous_pointsToScheme qD)
  -- Use compactness of the constructible topology on `V` to find a point mapping to the generic point of `|Z|`.
  have : IsAffine V.1.toScheme := V.2
  have : CompactSpace (WithConstructibleTopology V.1.toScheme) :=
    compactSpace_withConstructibleTopology
  let ιNonempty := { D : V.1.toScheme.affineOpens // (D.1 : Set V.1.toScheme).Nonempty }
  let Fset : ιNonempty → Set (WithConstructibleTopology V.1.toScheme) :=
    fun D => WithTopology.ofTopology (t := constructibleTopology V.1.toScheme) ⁻¹' Sat D.1
  have hFclosed : ∀ D : ιNonempty, IsClosed (Fset D) := fun D =>
    WithConstructibleTopology.isClosed_iff.mpr
      ((hSat_compact D.1).isClosed_constructibleTopology_of_isOpen (hSat_open D.1))
  have hFne : (⋂ D : ιNonempty, Fset D).Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subfamily_closed Fset hFclosed
      (by rw [hEmpty]; exact Set.disjoint_empty _)
    -- Every finite intersection of `φ '' (V.1.ι '' D.1)` and `φ '' V.1` is nonempty in the irreducible space `|Z|`.
    have hInter_ne : (φ '' (V.1 : Set U) ∩ ⋂ D ∈ t, φ '' (V.1.ι '' (D.1.1 : Set V.1.toScheme))).Nonempty := by
      have hV_open : IsOpen (φ '' (V.1 : Set U)) := hφ_open _ V.1.isOpen
      have hV_ne : (φ '' (V.1 : Set U)).Nonempty := ⟨φ u_init, u_init, hV_mem, rfl⟩
      have hbi : ∀ s : Finset ιNonempty, IsOpen (⋂ D ∈ s, φ '' (V.1.ι '' (D.1.1 : Set V.1.toScheme))) ∧
          (⋂ D ∈ s, φ '' (V.1.ι '' (D.1.1 : Set V.1.toScheme))).Nonempty := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert D s _ ih =>
          rw [Finset.set_biInter_insert]
          have hDo : IsOpen (φ '' (V.1.ι '' (D.1.1 : Set V.1.toScheme))) :=
            hφ_open _ (V.1.ι.isOpenEmbedding.isOpenMap _ D.1.1.isOpen)
          obtain ⟨vD, hvD⟩ := D.2
          have hDne : (φ '' (V.1.ι '' (D.1.1 : Set V.1.toScheme))).Nonempty :=
            ⟨φ (V.1.ι vD), V.1.ι vD, ⟨vD, hvD, rfl⟩, rfl⟩
          exact ⟨hDo.inter ih.1, nonempty_preirreducible_inter hDo ih.1 hDne ih.2⟩
      exact nonempty_preirreducible_inter hV_open (hbi t).1 hV_ne (hbi t).2
    obtain ⟨y, ⟨uV, huV, rfl⟩, hyInter⟩ := hInter_ne
    let vV : V.1.toScheme := ⟨uV, huV⟩
    have hv_mem : (WithTopology.toTopology (constructibleTopology V.1.toScheme) vV) ∈ ⋂ D ∈ t, Fset D := by
      refine Set.mem_iInter₂.mpr fun D hDt => ?_
      exact Set.mem_iInter₂.mp hyInter D hDt
    exact Set.disjoint_left.mp ht (Set.mem_univ _) hv_mem
  obtain ⟨v₀_raw, hv₀⟩ := hFne
  let v₀ : V.1.toScheme := WithTopology.ofTopology (t := constructibleTopology V.1.toScheme) v₀_raw
  have hv₀_mem : ∀ D : V.1.toScheme.affineOpens, (D.1 : Set V.1.toScheme).Nonempty → v₀ ∈ Sat D :=
    fun D hD => Set.mem_iInter.mp hv₀ ⟨D, hD⟩
  -- Deduce `IsGenericPoint (φ (V.1.ι v₀)) Set.univ`.
  have hgen0 : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (φ (V.1.ι v₀)) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro y
    simp only [Set.mem_univ, iff_true]
    rw [specializes_iff_forall_open]
    intro O hO hyO
    have hV_open : IsOpen (φ '' (V.1 : Set U)) := hφ_open _ V.1.isOpen
    have hV_ne : (φ '' (V.1 : Set U)).Nonempty := ⟨φ u_init, u_init, hV_mem, rfl⟩
    obtain ⟨y', ⟨u', hu'V, rfl⟩, hy'O⟩ :=
      nonempty_preirreducible_inter hV_open hO hV_ne ⟨y, hyO⟩
    let v' : V.1.toScheme := ⟨u', hu'V⟩
    have hv'O : v' ∈ (V.1.ι ⁻¹' (φ ⁻¹' O)) := hy'O
    have hOpenPre : IsOpen (V.1.ι ⁻¹' (φ ⁻¹' O)) :=
      (hφ_cont.comp V.1.ι.continuous).isOpen_preimage O hO
    obtain ⟨_, ⟨D_open, hD_aff, rfl⟩, hv'D, hDsub⟩ :=
      V.1.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hv'O hOpenPre
    let D : V.1.toScheme.affineOpens := ⟨D_open, hD_aff⟩
    obtain ⟨_, ⟨v₂, hv₂D, rfl⟩, hφ_eq⟩ := hv₀_mem D ⟨v', hv'D⟩
    rw [← hφ_eq]
    exact hDsub hv₂D
  -- Generalize `V.1.ι v₀` to a generic point `z` of an irreducible component `C` of `U`.
  obtain ⟨C, hC, hv₀C⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {V.1.ι v₀} isIrreducible_singleton
  obtain ⟨z, hz⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  refine ⟨z, C, hC, hz, ?_⟩
  have hmem_cl : φ (V.1.ι v₀) ∈ closure {φ z} := by
    have hv₀_cl : V.1.ι v₀ ∈ closure {z} := by
      rw [hz.def]
      exact hv₀C (Set.mem_singleton _)
    have := image_closure_subset_closure_image hφ_cont ⟨V.1.ι v₀, hv₀_cl, rfl⟩
    simpa only [Set.image_singleton] using this
  have hsub : Set.univ ⊆ closure {φ z} := by
    rw [← hgen0.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hmem_cl) isClosed_closure
  exact Set.Subset.antisymm (Set.subset_univ _) hsub

end HodgeAtoms.Stack
