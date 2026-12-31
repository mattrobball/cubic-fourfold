module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Quasi-compactness and local finite type of an algebraic space quotient dominated by a finite-type stack

If `Q` is an algebraic space over a scheme `S` with a locally finite-type étale atlas
`q : U ⟶ Q`, and `π' : X ⟶ Q` is a morphism over `S` from a finite-type stack `X` that is
surjective on geometric points, then `Q ⟶ S` is quasi-compact (`IsQuasiCompactHom`) and locally
of finite type on some étale presentation (`HoldsViaSome @LocallyOfFiniteType`), i.e. of finite
type in the sense of Conrad Theorem 1.1(1) and Stacks Project Tag 06FR.

Over a quasi-compact, quasi-separated base `S`, the companion lemma
`chartDescent_etaleQuotientFiniteType_of_compactSpace` upgrades this to the v1 global-atlas
predicate `dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace Q)`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An algebraic space `Q` over a scheme `S` admitting a locally finite-type étale atlas
`q : U ⟶ Q` and a geometric-point-surjective morphism `π' : X ⟶ Q` from a finite-type stack `X`
over `S` has structure morphism `Q ⟶ S` quasi-compact (`IsQuasiCompactHom`) and locally of finite
type on some étale presentation (`HoldsViaSome @LocallyOfFiniteType`). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.chart_descent.etale_quotient_finite_type"]
theorem chartDescent_etaleQuotientFiniteType {S : Scheme.{u}}
    (X : StackOver S)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (U : Over S) [LocallyOfFiniteType U.hom]
    (Q : Over (AlgSpace.ofScheme.obj S))
    (q : (Over.post AlgSpace.ofScheme).obj U ⟶ Q)
    (hqAtlas : EtaleAtlas q.left.hom)
    (π' : StackOver.Hom X (StackOver.ofAlgSpace Q))
    (hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (m : Q.left.obj.obj (op (Spec (.of K)))),
      ∃ (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) X.X),
        pt Q.left.obj ((π'.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((x.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
              ULift.up (Discrete.mk (𝟙 (Spec (.of K))))))) = m) :
    IsQuasiCompactHom Q.hom.hom ∧ HoldsViaSome @LocallyOfFiniteType Q.hom.hom := by
  classical
  have hLFT : HoldsViaSome @LocallyOfFiniteType Q.hom.hom := by
    let qa : yoneda.obj U.left ⟶ Q.left.obj := q.left.hom
    let q0 : Q.left.obj ⟶ yoneda.obj S := Q.hom.hom
    refine ⟨⟨U.left, qa, hqAtlas⟩, ?_⟩
    have hqOver : qa ≫ q0 = yoneda.map U.hom :=
      congrArg (fun f => f.hom) (Over.w q)
    change LocallyOfFiniteType (yoneda.preimage (qa ≫ q0))
    rw [hqOver, yoneda.preimage_map]
    infer_instance
  have hQC : IsQuasiCompactHom Q.hom.hom := by
    obtain ⟨_, A, hAqc, _⟩ := hFT
    let strA : A.U ⟶ S := X.atlasStr A
    let uA : yoneda.obj A.U ⟶ Q.left.obj :=
      homOfStrongTrans (Pseudofunctor.StrongTrans.vcomp A.map π'.left)
    have huA_comp : uA ≫ Q.hom.hom = yoneda.map strA := by
      ext T f
      change Q.hom.hom.app T (uA.app T f) = f ≫ strA
      have h1 : Q.hom.hom.app T (uA.app T f) =
          (StackOver.ofAlgSpace Q).str
            ((π'.left.app ⟨T⟩).toFunctor.obj
              ((A.map.app ⟨T⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T.unop ⟶ A.U)) from ⟨⟨f⟩⟩))) := rfl
      rw [h1, π'.str_app]
      let idAU : (schemeStack A.U).toSchPseudofunctor.obj ⟨op A.U⟩ := ⟨⟨𝟙 A.U⟩⟩
      have hf_eq : (show (schemeStack A.U).toSchPseudofunctor.obj ⟨T⟩ from ⟨⟨f⟩⟩) =
          ((schemeStack A.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj idAU := by
        apply pt_injective (P := yoneda.obj A.U)
        exact (Category.comp_id f).symm
      rw [hf_eq]
      let m₁ := (X.toBase.app ⟨T⟩).toFunctor.map
        ((A.map.naturality f.op.toLoc).hom.toNatTrans.app idAU)
      let m₂ := (X.toBase.naturality f.op.toLoc).hom.toNatTrans.app
        ((A.map.app ⟨op A.U⟩).toFunctor.obj idAU)
      exact (hom_eq (yoneda.obj S) (m₁ ≫ m₂)).trans (pt_map (yoneda.obj S) f _)
    have hres : ∀ {T Y : Scheme.{u}}, IsSpecOfField T → ∀ f : T ⟶ Y,
        ∃ (y : Y) (k : T ⟶ Spec (Y.residueField y)), k ≫ Y.fromSpecResidueField y = f := by
      intro T Y hT f
      obtain ⟨k, hk, ⟨e⟩⟩ := hT
      let _ := hk.toField
      have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y (e.inv ≫ f)
      exact ⟨_, e.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
    intro V hV s
    change CompactSpace (Points (Limits.pullback Q.hom.hom (yoneda.map s)))
    let Z : Scheme.{u} := Limits.pullback strA s
    have : QuasiCompact strA := hAqc
    have : QuasiCompact (Limits.pullback.snd strA s) := inferInstance
    have hZ_cpt : CompactSpace Z :=
      QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd strA s)
    let m : yoneda.obj Z ⟶ Limits.pullback Q.hom.hom (yoneda.map s) :=
      Limits.pullback.lift
        (yoneda.map (Limits.pullback.fst strA s) ≫ uA)
        (yoneda.map (Limits.pullback.snd strA s))
        (by
          rw [Category.assoc, huA_comp]
          exact (yoneda.map_comp _ _).symm.trans
            ((congrArg yoneda.map (Limits.pullback.condition (f := strA) (g := s))).trans
              (yoneda.map_comp _ _)))
    let fZ : Z → Points (Limits.pullback Q.hom.hom (yoneda.map s)) :=
      fun z => Points.map m (schemePoint Z z)
    have hfZ_cont : Continuous fZ :=
      continuous_iSup_rng (i := Z) (continuous_iSup_rng (i := m) continuous_coinduced_rng)
    have hfZ_surj : Function.Surjective fZ := by
      refine Points.ind fun ⟨T, hT, z⟩ => ?_
      obtain ⟨k, hk, ⟨e⟩⟩ := hT
      let _ : Field k := hk.toField
      let K : Type u := AlgebraicClosure k
      let j : Spec (.of K) ⟶ T :=
        Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ e.inv
      let x : Q.left.obj.obj (op T) :=
        (Limits.pullback.fst Q.hom.hom (yoneda.map s)).app (op T) z
      let v : T ⟶ V :=
        (Limits.pullback.snd Q.hom.hom (yoneda.map s)).app (op T) z
      have hxv : Q.hom.hom.app (op T) x = v ≫ s :=
        ConcreteCategory.congr_hom
          (congr_app (Limits.pullback.condition (f := Q.hom.hom) (g := yoneda.map s)) (op T)) z
      let xK : Q.left.obj.obj (op (Spec (.of K))) := Q.left.obj.map j.op x
      obtain ⟨xMap, hxMap⟩ := hSurj K xK
      obtain ⟨R, π, hsurj⟩ := A.isSurjective.2.2 (Spec (.of K)) xMap
      let g : π.U ⟶ Spec (.of K) := yoneda.preimage (π.a ≫ R.toBase)
      let h : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
      have hg_eq : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
      have hh_eq : yoneda.map h = π.a ≫ R.toSource := yoneda.map_preimage _
      obtain ⟨w, -⟩ := hsurj.1 (default : Spec (.of K))
      let L : Scheme.{u} := Spec (π.U.residueField w)
      have hL : IsSpecOfField L := ⟨π.U.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let kL : L ⟶ π.U := π.U.fromSpecResidueField w
      let iK : L ⟶ Spec (.of K) := kL ≫ g
      let i : L ⟶ T := iK ≫ j
      let wL : L ⟶ A.U := kL ≫ h
      let r : R.space.obj (op L) := π.a.app (op L) kL
      let c := (R.equiv (op L)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨r⟩⟩)
      have hcfst : pt (yoneda.obj A.U) c.fst = wL := by
        change (π.a ≫ R.toSource).app (op L) kL = kL ≫ h; rw [← hh_eq]; rfl
      have hcsnd : pt (yoneda.obj (Spec (.of K))) c.snd = iK := by
        change (π.a ≫ R.toBase).app (op L) kL = kL ≫ g; rw [← hg_eq]; rfl
      have hcfst_eq : (show (schemeStack A.U).toSchPseudofunctor.obj ⟨op L⟩ from ⟨⟨wL⟩⟩) = c.fst :=
        pt_injective (P := yoneda.obj A.U) hcfst.symm
      have hcsnd_eq : c.snd = (show (schemeStack (Spec (.of K))).toSchPseudofunctor.obj ⟨op L⟩ from
          ⟨⟨iK⟩⟩) :=
        pt_injective (P := yoneda.obj (Spec (.of K))) hcsnd
      have huA_eq : uA.app (op L) wL = Q.left.obj.map i.op x := by
        have hiso : (A.map.app ⟨op L⟩).toFunctor.obj ⟨⟨wL⟩⟩ ≅
            (xMap.app ⟨op L⟩).toFunctor.obj ⟨⟨iK⟩⟩ :=
          (A.map.app ⟨op L⟩).toFunctor.mapIso (eqToIso hcfst_eq) ≪≫
            c.iso ≪≫
            (xMap.app ⟨op L⟩).toFunctor.mapIso (eqToIso hcsnd_eq)
        have h1 : uA.app (op L) wL =
            pt Q.left.obj ((π'.left.app ⟨op L⟩).toFunctor.obj
              ((xMap.app ⟨op L⟩).toFunctor.obj ⟨⟨iK⟩⟩)) :=
          hom_eq Q.left.obj ((π'.left.app ⟨op L⟩).toFunctor.map hiso.hom)
        have hnat_x : (xMap.app ⟨op L⟩).toFunctor.obj ⟨⟨iK⟩⟩ ≅
            (X.X.toSchPseudofunctor.map iK.op.toLoc).toFunctor.obj
              ((xMap.app ⟨op (Spec (.of K))⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
                  ⟨⟨𝟙 (Spec (.of K))⟩⟩)) := by
          have hiK_eq : (show (schemeStack (Spec (.of K))).toSchPseudofunctor.obj ⟨op L⟩ from
              ⟨⟨iK⟩⟩) =
              ((schemeStack (Spec (.of K))).toSchPseudofunctor.map iK.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
                  ⟨⟨𝟙 (Spec (.of K))⟩⟩) := by
            apply pt_injective (P := yoneda.obj (Spec (.of K)))
            exact (Category.comp_id iK).symm
          exact (xMap.app ⟨op L⟩).toFunctor.mapIso (eqToIso hiK_eq) ≪≫
            (Cat.Hom.toNatIso (xMap.naturality iK.op.toLoc)).app _
        have h2 : pt Q.left.obj ((π'.left.app ⟨op L⟩).toFunctor.obj
              ((xMap.app ⟨op L⟩).toFunctor.obj ⟨⟨iK⟩⟩)) =
            Q.left.obj.map iK.op xK := by
          have h2a := hom_eq Q.left.obj ((π'.left.app ⟨op L⟩).toFunctor.map hnat_x.hom)
          have h2b := hom_eq Q.left.obj
            (((Cat.Hom.toNatIso (π'.left.naturality iK.op.toLoc)).symm.app
              ((xMap.app ⟨op (Spec (.of K))⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
                  ⟨⟨𝟙 (Spec (.of K))⟩⟩))).hom)
          have h2c : pt Q.left.obj
              (((ofAlgSpace Q.left).toSchPseudofunctor.map iK.op.toLoc).toFunctor.obj
                ((π'.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj
                  ((xMap.app ⟨op (Spec (.of K))⟩).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
                      ⟨⟨𝟙 (Spec (.of K))⟩⟩)))) = Q.left.obj.map iK.op xK :=
            (pt_map Q.left.obj iK _).trans (congrArg (Q.left.obj.map iK.op) hxMap)
          exact h2a.trans (h2b.symm.trans h2c)
        have h3 : Q.left.obj.map iK.op xK = Q.left.obj.map i.op x := by
          change (Q.left.obj.map j.op ≫ Q.left.obj.map iK.op) x = Q.left.obj.map (iK ≫ j).op x
          rw [← Q.left.obj.map_comp]
          rfl
        exact h1.trans (h2.trans h3)
      have hcommZ : wL ≫ strA = (i ≫ v) ≫ s := by
        have h1 := ConcreteCategory.congr_hom (congr_app huA_comp (op L)) wL
        change Q.hom.hom.app (op L) (uA.app (op L) wL) = wL ≫ strA at h1
        rw [← h1, huA_eq, NatTrans.naturality_apply Q.hom.hom i.op x]
        change i ≫ Q.hom.hom.app (op T) x = (i ≫ v) ≫ s
        rw [hxv]
        exact (Category.assoc i v s).symm
      let lZ : L ⟶ Z := Limits.pullback.lift wL (i ≫ v) hcommZ
      obtain ⟨z₀, k', hk'⟩ := hres hL lZ
      refine ⟨z₀, ?_⟩
      simp only [fZ, schemePoint, Points.map_mk]
      refine Points.sound ⟨L, hL, k', i, ?_⟩
      have hpb := (Limits.Types.isPullback_iff _ _ _ _).1
        ((IsPullback.of_hasPullback Q.hom.hom (yoneda.map s)).app (op L))
      apply hpb.2.1
      constructor
      · have hn1 := NatTrans.naturality_apply (Limits.pullback.fst Q.hom.hom (yoneda.map s)) k'.op
          (m.app (op (Spec (Z.residueField z₀))) (Z.fromSpecResidueField z₀))
        have hn2 := NatTrans.naturality_apply (Limits.pullback.fst Q.hom.hom (yoneda.map s)) i.op z
        change (Limits.pullback.fst Q.hom.hom (yoneda.map s)).app (op L)
            ((Limits.pullback Q.hom.hom (yoneda.map s)).map k'.op
              (m.app _ (Z.fromSpecResidueField z₀))) =
          (Limits.pullback.fst Q.hom.hom (yoneda.map s)).app (op L)
            ((Limits.pullback Q.hom.hom (yoneda.map s)).map i.op z)
        rw [hn1, hn2]
        have hm1 : m ≫ Limits.pullback.fst Q.hom.hom (yoneda.map s) =
            yoneda.map (Limits.pullback.fst strA s) ≫ uA :=
          Limits.pullback.lift_fst _ _ _
        have hm1_app : (Limits.pullback.fst Q.hom.hom (yoneda.map s)).app
            (op (Spec (Z.residueField z₀)))
            (m.app (op (Spec (Z.residueField z₀))) (Z.fromSpecResidueField z₀)) =
            uA.app (op (Spec (Z.residueField z₀)))
              (Z.fromSpecResidueField z₀ ≫ Limits.pullback.fst strA s) :=
          ConcreteCategory.congr_hom (congr_app hm1 (op (Spec (Z.residueField z₀))))
            (Z.fromSpecResidueField z₀)
        rw [hm1_app, ← NatTrans.naturality_apply uA k'.op]
        change uA.app (op L) (k' ≫ Z.fromSpecResidueField z₀ ≫ Limits.pullback.fst strA s) =
          Q.left.obj.map i.op x
        rw [← Category.assoc, hk', Limits.pullback.lift_fst]
        exact huA_eq
      · have hn1 := NatTrans.naturality_apply (Limits.pullback.snd Q.hom.hom (yoneda.map s)) k'.op
          (m.app (op (Spec (Z.residueField z₀))) (Z.fromSpecResidueField z₀))
        have hn2 := NatTrans.naturality_apply (Limits.pullback.snd Q.hom.hom (yoneda.map s)) i.op z
        change (Limits.pullback.snd Q.hom.hom (yoneda.map s)).app (op L)
            ((Limits.pullback Q.hom.hom (yoneda.map s)).map k'.op
              (m.app _ (Z.fromSpecResidueField z₀))) =
          (Limits.pullback.snd Q.hom.hom (yoneda.map s)).app (op L)
            ((Limits.pullback Q.hom.hom (yoneda.map s)).map i.op z)
        rw [hn1, hn2]
        have hm2 : m ≫ Limits.pullback.snd Q.hom.hom (yoneda.map s) =
            yoneda.map (Limits.pullback.snd strA s) :=
          Limits.pullback.lift_snd _ _ _
        have hm2_app : (Limits.pullback.snd Q.hom.hom (yoneda.map s)).app
            (op (Spec (Z.residueField z₀)))
            (m.app (op (Spec (Z.residueField z₀))) (Z.fromSpecResidueField z₀)) =
            Z.fromSpecResidueField z₀ ≫ Limits.pullback.snd strA s :=
          ConcreteCategory.congr_hom (congr_app hm2 (op (Spec (Z.residueField z₀))))
            (Z.fromSpecResidueField z₀)
        rw [hm2_app]
        change k' ≫ Z.fromSpecResidueField z₀ ≫ Limits.pullback.snd strA s = i ≫ v
        rw [← Category.assoc, hk', Limits.pullback.lift_snd]
    have hrange := hfZ_surj.range_eq
    rw [← isCompact_univ_iff, ← hrange]
    exact isCompact_range hfZ_cont
  exact ⟨hQC, hLFT⟩

end HodgeAtoms.Stack
