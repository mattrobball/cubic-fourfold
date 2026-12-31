module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Homology.MapHomologicalComplexMonoidalTensorator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_single_tensor
public noncomputable section
open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_singleRow_pullback"]
theorem dmTraceKernel_singleRow_pullback
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (F : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [F.Additive] [F.Monoidal] [F.IsLeftAdjoint]
    {M N : SheafOfModules.{w} (ringCatSheaf R)}
    {M' N' : SheafOfModules.{w} (ringCatSheaf S)}
    (α : F.obj M ⟶ M') (β : F.obj N ⟶ N') (n : ℤ) :
    let AY := SheafOfModules.{w} (ringCatSheaf R)
    let AX := SheafOfModules.{w} (ringCatSheaf S)
    let c := ComplexShape.up ℤ
    let P := F.mapHomologicalComplex c
    letI := (SchemeFlatCochain.sourceData R).monoidal
    letI := (SchemeFlatCochain.sourceData S).monoidal
    let K : CochainComplex AY ℤ :=
      (CochainComplex.singleFunctor AY 0).obj M
    let T : CochainComplex AY ℤ :=
      (CochainComplex.singleFunctor AY n).obj N
    let r : HomologicalComplex.tensorObj K T ≅
        (CochainComplex.singleFunctor AY n).obj (M ⊗ N) :=
      ((curriedTensor AY).mapBifunctorSingleRowZeroNatIso M).app T ≪≫
        (HomologicalComplex.singleMapHomologicalComplex (tensorLeft M) c n).app N
    let K' : CochainComplex AX ℤ :=
      (CochainComplex.singleFunctor AX 0).obj M'
    let T' : CochainComplex AX ℤ :=
      (CochainComplex.singleFunctor AX n).obj N'
    let r' : HomologicalComplex.tensorObj K' T' ≅
        (CochainComplex.singleFunctor AX n).obj (M' ⊗ N') :=
      ((curriedTensor AX).mapBifunctorSingleRowZeroNatIso M').app T' ≪≫
        (HomologicalComplex.singleMapHomologicalComplex (tensorLeft M') c n).app
          N'

    let s0 := (HomologicalComplex.singleMapHomologicalComplex F c 0).hom.app M ≫
      (CochainComplex.singleFunctor AX 0).map α
    let sn := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app N ≫
      (CochainComplex.singleFunctor AX n).map β
    let sMn := (HomologicalComplex.singleMapHomologicalComplex F c n).hom.app (M ⊗ N)
    let δF := Functor.OplaxMonoidal.δ F M N
    let δG := Functor.OplaxMonoidal.δ P K T
    let tensorS := HomologicalComplex.tensorHom s0 sn
    let u0 := (HomologicalComplex.singleObjXSelf c 0 M).inv
    let un := (HomologicalComplex.singleObjXSelf c n N).inv
    let u0' := (HomologicalComplex.singleObjXSelf c 0 M').inv
    let un' := (HomologicalComplex.singleObjXSelf c n N').inv
    let v := (HomologicalComplex.singleObjXSelf c n (M ⊗ N)).hom
    let v' := (HomologicalComplex.singleObjXSelf c n (M' ⊗ N')).hom
    let ιKT := HomologicalComplex.ιTensorObj K T 0 n n (zero_add n)
    let ιK'T' := HomologicalComplex.ιTensorObj K' T' 0 n n (zero_add n)

    P.map r.hom ≫ sMn ≫ (CochainComplex.singleFunctor AX n).map (δF ≫ (α ⊗ₘ β)) =
      δG ≫ tensorS ≫ r'.hom := by
  intro AY AX c P K T r K' T' r' s0 sn sMn δF δG tensorS u0 un u0' un' v v' ιKT ιK'T'
  letI := (SchemeFlatCochain.sourceData R).monoidal
  letI := (SchemeFlatCochain.sourceData S).monoidal
  have hinv : sMn ≫ (CochainComplex.singleFunctor AX n).map (δF ≫ (α ⊗ₘ β)) ≫ r'.inv =
      P.map r.inv ≫ δG ≫ tensorS := by
    have hr_inv : r.inv.f n = v ≫ (u0 ⊗ₘ un) ≫ ιKT := by
      dsimp only [r, Iso.trans_inv, Iso.app_inv, HomologicalComplex.comp_f]
      rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        Functor.mapBifunctorSingleRowZeroNatIso_inv_app_f, Category.assoc,
        tensorHom_def', Category.assoc]
      rfl
    have hr'_inv : r'.inv.f n = v' ≫ (u0' ⊗ₘ un') ≫ ιK'T' := by
      dsimp only [r', Iso.trans_inv, Iso.app_inv, HomologicalComplex.comp_f]
      rw [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
        Functor.mapBifunctorSingleRowZeroNatIso_inv_app_f, Category.assoc,
        tensorHom_def', Category.assoc]
      rfl
    have hc0 : F.map u0 ≫ s0.f 0 = α ≫ u0' := by
      dsimp only [u0, s0, u0', comp_f, CochainComplex.singleFunctor]
      rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
        ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have hcn : F.map un ≫ sn.f n = β ≫ un' := by
      dsimp only [un, sn, un', comp_f, CochainComplex.singleFunctor]
      rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self, single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
        ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = n
    · subst i
      have hL : (sMn ≫ (CochainComplex.singleFunctor AX n).map (δF ≫ (α ⊗ₘ β)) ≫ r'.inv).f n =
          F.map v ≫ (δF ≫ (α ⊗ₘ β)) ≫ (u0' ⊗ₘ un') ≫ ιK'T' := by
        simp only [HomologicalComplex.comp_f]
        dsimp only [sMn]
        rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
        change F.map v ≫ (HomologicalComplex.singleObjXSelf c n (F.obj (M ⊗ N))).inv ≫
            ((HomologicalComplex.single AX c n).map (δF ≫ (α ⊗ₘ β))).f n ≫ (r'.inv).f n = _
        rw [HomologicalComplex.single_map_f_self, hr'_inv]
        dsimp only [v']
        simp only [Category.assoc]
        simp only [Iso.inv_hom_id_assoc]
      have hR : (P.map r.inv ≫ δG ≫ tensorS).f n =
          F.map v ≫ (δF ≫ (α ⊗ₘ β)) ≫ (u0' ⊗ₘ un') ≫ ιK'T' := by
        simp only [HomologicalComplex.comp_f]
        change F.map (r.inv.f n) ≫ δG.f n ≫ tensorS.f n = _
        rw [hr_inv]
        simp only [Functor.map_comp, Category.assoc]
        have hδKT :
            F.map ιKT ≫ δG.f n =
              Functor.OplaxMonoidal.δ F (K.X 0) (T.X n) ≫
                HomologicalComplex.ιTensorObj (P.obj K) (P.obj T) 0 n n (zero_add n) :=
          by
            apply (cancel_mono ((Functor.LaxMonoidal.μ P K T).f n)).mp
            rw [Category.assoc, Category.assoc, ← comp_f, Functor.Monoidal.δ_μ, id_f]
            erw [Category.comp_id (F.map ιKT),
              Stacks.CategoryTheory.Functor.ι_mu_mapHomologicalComplex F K T 0 n n (zero_add n),
              Functor.Monoidal.δ_μ_assoc]
        have hstep :
            F.map ιKT ≫ δG.f n ≫ tensorS.f n =
              Functor.OplaxMonoidal.δ F (K.X 0) (T.X n) ≫
                HomologicalComplex.ιTensorObj (P.obj K) (P.obj T) 0 n n (zero_add n) ≫
                tensorS.f n := by
          rw [← Category.assoc, hδKT]
          simp only [Category.assoc]
        rw [hstep]
        have hT :
            HomologicalComplex.ιTensorObj (P.obj K) (P.obj T) 0 n n (zero_add n) ≫
                tensorS.f n = (s0.f 0 ⊗ₘ sn.f n) ≫ ιK'T' := by
          dsimp only [tensorS, ιK'T']
          exact HomologicalComplex.ι_tensorHom s0 sn 0 n n (zero_add n)
        rw [hT]
        have hstep2 :
            F.map (u0 ⊗ₘ un) ≫ Functor.OplaxMonoidal.δ F (K.X 0) (T.X n) ≫
                (s0.f 0 ⊗ₘ sn.f n) ≫ ιK'T' =
              δF ≫ (F.map u0 ⊗ₘ F.map un) ≫ (s0.f 0 ⊗ₘ sn.f n) ≫ ιK'T' := by
          rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural F u0 un]
          simp only [Category.assoc]
          rfl
        rw [hstep2]
        have hstep3 :
            (F.map u0 ⊗ₘ F.map un) ≫ (s0.f 0 ⊗ₘ sn.f n) ≫ ιK'T' =
              ((F.map u0 ≫ s0.f 0) ⊗ₘ (F.map un ≫ sn.f n)) ≫ ιK'T' := by
          rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
        rw [hstep3, hc0, hcn, tensorHom_comp_tensorHom_assoc]
      rw [hL, hR]
    · have hz : Limits.IsZero
          ((P.obj ((CochainComplex.singleFunctor AY n).obj (M ⊗ N))).X i) :=
        F.map_isZero (HomologicalComplex.isZero_single_obj_X c n (M ⊗ N) i hi)
      exact hz.eq_of_src _ _
  let Z := P.map r.hom ≫ sMn ≫ (CochainComplex.singleFunctor AX n).map (δF ≫ (α ⊗ₘ β))
  let Y0 := δG ≫ tensorS
  change Z = Y0 ≫ r'.hom
  have hZ : Z ≫ r'.inv = Y0 := by
    dsimp only [Z, Y0]
    simp only [Category.assoc]
    rw [hinv]
    rw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  calc
    Z = (Z ≫ r'.inv) ≫ r'.hom := by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    _ = Y0 ≫ r'.hom := congrArg (fun t => t ≫ r'.hom) hZ

end HodgeAtoms.Stack
