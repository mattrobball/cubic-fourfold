module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveBundle__trivialDual_isIso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Dual assembly step: given the isomorphism `ψ : 𝒪_T^∨ ≅ s^* 𝒪(1)` intertwining the pulled-back
universal degree-one quotient with `q` (the conclusion of
`projectiveCompletionGraphSection_schemeQuot`), and `g : 𝒪_T ⟶ F`, `p : F ⟶ 𝒪_T` with
`g ≫ p = 𝟙`, the pullback along `s` of the tautological inclusion followed by `π^* p` is an
isomorphism, since its dual is `ψ` up to the canonical identifications. -/
@[blueprint "projectiveCompletionGraphSection_schemeCoord_of_quot"]
theorem projectiveCompletionGraphSection_schemeCoord_of_quot
    {T : Scheme.{u}} (F : FiniteLocallyFreeSheaf T)
    (p : F ⟶ (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    (g : (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T) ⟶ F)
    (hgp : g ≫ p = 𝟙 _)
    (q : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent F).obj ⟶
      (dualQuasicoherent
        ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))).obj)
    (hq : Epi q)
    (hqg : q = (Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent F).obj ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map g.op).hom)
    (hs : (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T
        (dualQuasicoherent
          ((InvertibleSheaf.toFiniteLocallyFree T).obj
            (InvertibleSheaf.trivial T))).obj
        (dualQuasicoherent
          ((InvertibleSheaf.toFiniteLocallyFree T).obj
            (InvertibleSheaf.trivial T))).property)
        (projectiveBundleπ_trivialDual_isIso T) ≫
        @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
          (dualQuasicoherent F).obj
          (dualQuasicoherent
            ((InvertibleSheaf.toFiniteLocallyFree T).obj
              (InvertibleSheaf.trivial T))).obj
          (dualQuasicoherent F).property
          (dualQuasicoherent
            ((InvertibleSheaf.toFiniteLocallyFree T).obj
              (InvertibleSheaf.trivial T))).property q hq) ≫
        @Scheme.Modules.projectiveBundleπ T (dualQuasicoherent F).obj
          (dualQuasicoherent F).property = 𝟙 T)
    (ψ : (dualQuasicoherent
        ((InvertibleSheaf.toFiniteLocallyFree T).obj
          (InvertibleSheaf.trivial T))).obj ≅
        (Scheme.Modules.pullback
          (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T
              (dualQuasicoherent
                ((InvertibleSheaf.toFiniteLocallyFree T).obj
                  (InvertibleSheaf.trivial T))).obj
              (dualQuasicoherent
                ((InvertibleSheaf.toFiniteLocallyFree T).obj
                  (InvertibleSheaf.trivial T))).property)
            (projectiveBundleπ_trivialDual_isIso T) ≫
            @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
              (dualQuasicoherent F).obj
              (dualQuasicoherent
                ((InvertibleSheaf.toFiniteLocallyFree T).obj
                  (InvertibleSheaf.trivial T))).obj
              (dualQuasicoherent F).property
              (dualQuasicoherent
                ((InvertibleSheaf.toFiniteLocallyFree T).obj
                  (InvertibleSheaf.trivial T))).property q hq)).obj
          (schemeTautologicalO1 (dualQuasicoherent F)).obj)
    (hψ : (Scheme.Modules.pullbackId T).inv.app (dualQuasicoherent F).obj ≫ q ≫ ψ.hom =
        (Scheme.Modules.pullbackId T).inv.app F.dual.obj ≫
          ((Scheme.Modules.pullbackComp
            (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T
                (dualQuasicoherent
                  ((InvertibleSheaf.toFiniteLocallyFree T).obj
                    (InvertibleSheaf.trivial T))).obj
                (dualQuasicoherent
                  ((InvertibleSheaf.toFiniteLocallyFree T).obj
                    (InvertibleSheaf.trivial T))).property)
              (projectiveBundleπ_trivialDual_isIso T) ≫
              @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
                (dualQuasicoherent F).obj
                (dualQuasicoherent
                  ((InvertibleSheaf.toFiniteLocallyFree T).obj
                    (InvertibleSheaf.trivial T))).obj
                (dualQuasicoherent F).property
                (dualQuasicoherent
                  ((InvertibleSheaf.toFiniteLocallyFree T).obj
                    (InvertibleSheaf.trivial T))).property q hq)
            (@Scheme.Modules.projectiveBundleπ T (dualQuasicoherent F).obj
              (dualQuasicoherent F).property)) ≪≫
            Scheme.Modules.pullbackCongr hs).inv.app F.dual.obj ≫
          (Scheme.Modules.pullback
            (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T
                (dualQuasicoherent
                  ((InvertibleSheaf.toFiniteLocallyFree T).obj
                    (InvertibleSheaf.trivial T))).obj
                (dualQuasicoherent
                  ((InvertibleSheaf.toFiniteLocallyFree T).obj
                    (InvertibleSheaf.trivial T))).property)
              (projectiveBundleπ_trivialDual_isIso T) ≫
              @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
                (dualQuasicoherent F).obj
                (dualQuasicoherent
                  ((InvertibleSheaf.toFiniteLocallyFree T).obj
                    (InvertibleSheaf.trivial T))).obj
                (dualQuasicoherent F).property
                (dualQuasicoherent
                  ((InvertibleSheaf.toFiniteLocallyFree T).obj
                    (InvertibleSheaf.trivial T))).property q hq)).map
            (schemeDegreeOneQuotient F)) :
    let ODual := dualQuasicoherent
      ((InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T))
    let D := dualQuasicoherent F
    IsIso ((Scheme.Modules.pullback
        (@inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T ODual.obj ODual.property)
          (projectiveBundleπ_trivialDual_isIso T) ≫
          @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
            D.obj ODual.obj D.property ODual.property q hq)).map
        (schemeTautologicalIncl F ≫
          (Scheme.Modules.pullback
            (@Scheme.Modules.projectiveBundleπ T D.obj D.property)).map p.hom)) := by
  dsimp only
  let O := (InvertibleSheaf.toFiniteLocallyFree T).obj (InvertibleSheaf.trivial T)
  let D := dualQuasicoherent F
  let OD := dualQuasicoherent O
  let P := @Scheme.Modules.projectiveBundle T D.obj D.property
  let π : P ⟶ T := @Scheme.Modules.projectiveBundleπ T D.obj D.property
  let s : T ⟶ P := @inv _ _ _ _ (@Scheme.Modules.projectiveBundleπ T OD.obj OD.property)
    (projectiveBundleπ_trivialDual_isIso T) ≫
    @Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T)
      D.obj OD.obj D.property OD.property q hq
  let pullπ := Scheme.Modules.pullback π
  let pulls := Scheme.Modules.pullback s
  let i := Scheme.Modules.pullbackId T
  let c : pullπ ⋙ pulls ≅ Scheme.Modules.pullback (𝟙 T) :=
    Scheme.Modules.pullbackComp s π ≪≫ Scheme.Modules.pullbackCongr hs
  let a := c ≪≫ i
  let O' : T.Modules := O.dual.obj
  let F' : T.Modules := F.dual.obj
  let L : P.Modules := (schemeTautologicalO1 D).obj
  let dp := FiniteLocallyFreeSheaf.dualFunctor.map p.op
  let dg := FiniteLocallyFreeSheaf.dualFunctor.map g.op
  let dp' : O' ⟶ F' := dp.hom
  let dg' : F' ⟶ O' := dg.hom
  let Q : pullπ.obj F' ⟶ L := schemeDegreeOneQuotient F
  let j : O' ≅ pulls.obj L := ψ
  let q' : (Scheme.Modules.pullback (𝟙 T)).obj F' ⟶ O' := q
  have hq' : q' = i.hom.app F' ≫ dg' := hqg
  have hψ' : i.inv.app F' ≫ q' ≫ j.hom =
      i.inv.app F' ≫ c.inv.app F' ≫ pulls.map Q := hψ
  have hquot : dg' ≫ j.hom = a.inv.app F' ≫ pulls.map Q := by
    calc
      _ = i.inv.app F' ≫ q' ≫ j.hom := by
        rw [hq', Category.assoc, Iso.inv_hom_id_app_assoc]
      _ = _ := hψ'
  have hsplit : dp' ≫ dg' = 𝟙 O' := by
    have hh : dp ≫ dg = 𝟙 O.dual := by
      dsimp only [dp, dg]
      rw [← Functor.map_comp, ← op_comp, hgp, op_id]
      exact FiniteLocallyFreeSheaf.dualFunctor.map_id (op O)
    exact congrArg (fun f : O.dual ⟶ O.dual => f.hom) hh
  have hcoord : IsIso (pulls.map (pullπ.map dp' ≫ Q)) := by
    have hh : a.inv.app O' ≫ pulls.map (pullπ.map dp' ≫ Q) = j.hom := by
      calc
        _ = a.inv.app O' ≫ (pullπ ⋙ pulls).map dp' ≫ pulls.map Q :=
          congrArg (a.inv.app O' ≫ ·) (pulls.map_comp (pullπ.map dp') Q)
        _ = dp' ≫ a.inv.app F' ≫ pulls.map Q :=
          (a.inv.naturality_assoc dp' (pulls.map Q)).symm
        _ = dp' ≫ dg' ≫ j.hom := congrArg (dp' ≫ ·) hquot.symm
        _ = j.hom := by rw [← Category.assoc, hsplit, Category.id_comp]
    exact IsIso.of_isIso_fac_left hh
  -- Work in finite locally free sheaves so that dualization reflects isomorphisms.
  obtain ⟨incl, quot, codIso, hincl, hquotHom, hdual⟩ := schemeTautologicalIncl_flf F
  let f := incl ≫ (FiniteLocallyFreeSheaf.pullback π).map p
  let t := (FiniteLocallyFreeSheaf.pullback π).map dp ≫ quot
  have pullback_isIso_iff {X Y : Scheme.{u}} (s : X ⟶ Y)
      {M N : FiniteLocallyFreeSheaf Y} (k : M ⟶ N) :
      IsIso ((FiniteLocallyFreeSheaf.pullback s).map k) ↔
        IsIso ((Scheme.Modules.pullback s).map k.hom) := by
    rw [← ObjectProperty.isIso_hom_iff, FiniteLocallyFreeSheaf.pullback_map_hom]
    constructor
    · intro h
      have : IsIso ((Scheme.Modules.pullback s).map k.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s N).symm) :=
        IsIso.of_isIso_fac_left (f := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s M))
          rfl
      exact IsIso.of_isIso_fac_right
        (f := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s N).symm) rfl
    · intro h
      infer_instance
  let e (M : FiniteLocallyFreeSheaf T) :
      (((FiniteLocallyFreeSheaf.pullback π).obj M).obj : P.Modules) ≅
        pullπ.obj (M.obj : T.Modules) :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π M)
  let t' : (((FiniteLocallyFreeSheaf.pullback π).obj O.dual).obj : P.Modules) ⟶ L :=
    t.hom
  let quot' : (((FiniteLocallyFreeSheaf.pullback π).obj F.dual).obj : P.Modules) ⟶ L :=
    quot.hom
  let dpπ' : (((FiniteLocallyFreeSheaf.pullback π).obj O.dual).obj : P.Modules) ⟶
      ((FiniteLocallyFreeSheaf.pullback π).obj F.dual).obj :=
    ((FiniteLocallyFreeSheaf.pullback π).map dp).hom
  have hdpπ : dpπ' = (e O.dual).hom ≫ pullπ.map dp' ≫ (e F.dual).inv :=
    FiniteLocallyFreeSheaf.pullback_map_hom π dp
  have hquot' : (e F.dual).inv ≫ quot' = Q := hquotHom
  have ht : (e O.dual).inv ≫ t' = pullπ.map dp' ≫ Q := by
    have hcomp : t' = dpπ' ≫ quot' :=
      ObjectProperty.FullSubcategory.comp_hom _ ((FiniteLocallyFreeSheaf.pullback π).map dp) quot
    rw [hcomp, hdpπ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hquot']
  have htIso : IsIso ((FiniteLocallyFreeSheaf.pullback s).map t) := by
    have hh : pulls.map (e O.dual).inv ≫ pulls.map t' = pulls.map (pullπ.map dp' ≫ Q) :=
      (pulls.map_comp (e O.dual).inv t').symm.trans (congrArg pulls.map ht)
    have he : IsIso (pulls.map (e O.dual).inv) :=
      show IsIso (pulls.mapIso (e O.dual)).inv from inferInstance
    have hk : IsIso (pulls.map t') := IsIso.of_isIso_fac_left hh
    exact (pullback_isIso_iff s t).mpr hk
  -- Transport the quotient calculation through pullback and contravariant duality.
  have dualComposite {X Y : Scheme.{u}} (s : X ⟶ Y)
      {A B C D E K : FiniteLocallyFreeSheaf Y}
      (incl : A ⟶ B) (p : B ⟶ C) (dp : E ⟶ D) (quot : D ⟶ K)
      (eO : E ≅ C.dual) (eF : D ≅ B.dual) (eL : A.dual ≅ K)
      (hp : dp ≫ eF.hom = eO.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map p.op)
      (hi : eF.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map incl.op ≫ eL.hom = quot)
      (hq : IsIso ((FiniteLocallyFreeSheaf.pullback s).map (dp ≫ quot))) :
      IsIso ((FiniteLocallyFreeSheaf.pullback s).map (incl ≫ p)) := by
    let dual := FiniteLocallyFreeSheaf.dualFunctor (X := Y)
    let pull := FiniteLocallyFreeSheaf.pullback s
    let pd : C.dual ⟶ B.dual := dual.map p.op
    let incld : B.dual ⟶ A.dual := dual.map incl.op
    let fd : C.dual ⟶ A.dual := dual.map (incl ≫ p).op
    have hp' : dp ≫ eF.hom = eO.hom ≫ pd := hp
    have hi' : eF.hom ≫ incld ≫ eL.hom = quot := hi
    have hcomp : eO.hom ≫ fd ≫ eL.hom = dp ≫ quot := by
      have hop : fd = pd ≫ incld := dual.map_comp p.op incl.op
      calc
        _ = (eO.hom ≫ pd) ≫ incld ≫ eL.hom := by simp only [hop, Category.assoc]
        _ = (dp ≫ eF.hom) ≫ incld ≫ eL.hom :=
          congrArg (· ≫ incld ≫ eL.hom) hp'.symm
        _ = _ := by rw [Category.assoc, hi']
    have hmap : pull.map eO.hom ≫ pull.map fd ≫ pull.map eL.hom =
        pull.map (dp ≫ quot) := by
      calc
        _ = pull.map (eO.hom ≫ fd ≫ eL.hom) :=
          ((pull.map_comp eO.hom (fd ≫ eL.hom)).trans
            (congrArg (pull.map eO.hom ≫ ·) (pull.map_comp fd eL.hom))).symm
        _ = _ := congrArg pull.map hcomp
    have hO : IsIso (pull.map eO.hom) :=
      show IsIso (pull.mapIso eO).hom from inferInstance
    have hL : IsIso (pull.map eL.hom) :=
      show IsIso (pull.mapIso eL).hom from inferInstance
    have hmid : IsIso (pull.map fd ≫ pull.map eL.hom) := IsIso.of_isIso_fac_left hmap
    have hdualPull : IsIso (pull.map fd) :=
      IsIso.of_isIso_fac_right (f := pull.map eL.hom) rfl
    let eC := FiniteLocallyFreeSheaf.pullbackDualIso s C
    let eA := FiniteLocallyFreeSheaf.pullbackDualIso s A
    let b := pull.map (incl ≫ p)
    let bd : (pull.obj C).dual ⟶ (pull.obj A).dual :=
      FiniteLocallyFreeSheaf.dualFunctor.map b.op
    have hnat : eC.hom ≫ bd = pull.map fd ≫ eA.hom :=
      (FiniteLocallyFreeSheaf.pullbackDualIso_naturality s (incl ≫ p)).symm
    have hC : IsIso eC.hom := eC.isIso_hom
    have hA : IsIso eA.hom := eA.isIso_hom
    have hb : IsIso bd := IsIso.of_isIso_fac_left hnat
    have : IsIso (FiniteLocallyFreeSheaf.dualFunctor.map b.op) := hb
    have : (FiniteLocallyFreeSheaf.dualFunctor (X := X)).IsEquivalence := by
      rw [← FiniteLocallyFreeSheaf.dualEquiv_inverse]
      infer_instance
    have : IsIso b.op := isIso_of_reflects_iso b.op FiniteLocallyFreeSheaf.dualFunctor
    exact isIso_of_op b
  have hfIso : IsIso ((FiniteLocallyFreeSheaf.pullback s).map f) :=
    dualComposite s incl ((FiniteLocallyFreeSheaf.pullback π).map p)
      ((FiniteLocallyFreeSheaf.pullback π).map dp) quot
      (FiniteLocallyFreeSheaf.pullbackDualIso π O)
      (FiniteLocallyFreeSheaf.pullbackDualIso π F) codIso
      (FiniteLocallyFreeSheaf.pullbackDualIso_naturality π p) hdual htIso
  have hfMap : IsIso (pulls.map f.hom) := (pullback_isIso_iff s f).mp hfIso
  have hf : f.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π O) =
      schemeTautologicalIncl F ≫ (Scheme.Modules.pullback π).map p.hom := by
    simp only [f, ObjectProperty.FullSubcategory.comp_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom, Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]
    rw [← Category.assoc, hincl]
  change IsIso (pulls.map (schemeTautologicalIncl F ≫ pullπ.map p.hom))
  rw [← hf, pulls.map_comp]
  infer_instance

end HodgeAtoms.Stack
