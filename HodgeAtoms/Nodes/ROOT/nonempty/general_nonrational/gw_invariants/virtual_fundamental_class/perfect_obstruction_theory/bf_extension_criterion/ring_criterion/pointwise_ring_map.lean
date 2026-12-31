module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values

/-!
# Maps out of the inverse image of a sheaf of rings, given on pulled back sections

Let `g` be a geometric morphism from sheaves on `D` to sheaves on `C`. A map of sheaves of rings
`g⁻¹ B ⟶ A'` is the same as a family of ring maps `B(V) →+* A'(U)`, one for each section over `U`
of the inverse image of the sheaf represented by `V`, compatible with restriction in `U` and `V`.
-/

public section

open CategoryTheory CategoryTheory.Sheaf Opposite

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- A section of a sheaf that exists locally and is unique, for a condition stable under
restriction, exists globally. -/
theorem exists_section_of_locally_existsUnique (F : Sheaf K (Type w)) {U : D}
    (P : ∀ ⦃U' : D⦄, (U' ⟶ U) → F.obj.obj (op U') → Prop)
    (hres : ∀ ⦃U' U'' : D⦄ (f : U' ⟶ U) (k : U'' ⟶ U') (y : F.obj.obj (op U')),
      P f y → P (k ≫ f) (F.obj.map k.op y))
    (hun : ∀ ⦃U' : D⦄ (f : U' ⟶ U) (y y' : F.obj.obj (op U')), P f y → P f y' → y = y')
    (S : Sieve U) (hS : S ∈ K U)
    (hex : ∀ ⦃U' : D⦄ (f : U' ⟶ U), S f → ∃ y : F.obj.obj (op U'), P f y) :
    ∃ y : F.obj.obj (op U), ∀ ⦃U' : D⦄ (f : U' ⟶ U), S f → P f (F.obj.map f.op y) := by
  have hF : Presieve.IsSheafFor F.obj S.arrows :=
    (isSheaf_iff_isSheaf_of_type K F.obj).1 F.property S hS
  choose y hy using hex
  let fam : Presieve.FamilyOfElements F.obj S.arrows := fun U' f hf => y f hf
  have hfam : fam.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro U' U'' f k hf
    exact hun _ _ _ (hy _ _) (hres f k _ (hy f hf))
  refine ⟨hF.amalgamate fam hfam, fun U' f hf => ?_⟩
  rw [hF.valid_glue hfam f hf]
  exact hy f hf

/-- Two maps out of the inverse image of a sheaf of rings that agree on pulled back sections are
equal. -/
theorem ringedInverseImage_hom_ext_sections (g : GeometricMorphism J K)
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    {a a' : (ringedInverseImage g).obj A ⟶ A'}
    (h : ∀ (V : C) (U : D)
      (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : A.obj.obj (op V)),
      cotangentPulledBackRingSections g a p x = cotangentPulledBackRingSections g a' p x) :
    a = a' := by
  apply ((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _).injective
  ext V x
  refine evaluateDirectImageSection_ext g
    (F := (sheafCompose K (forget CommRingCat.{w})).obj A') (V := V.unop) (fun U p => ?_)
  exact (evaluateDirectImageSection_ring g a p x).trans
    ((h V.unop U p x).trans (evaluateDirectImageSection_ring g a' p x).symm)

/-- Evaluation of a section of the direct image of a sheaf of rings is a ring map. -/
private theorem exists_evaluation_ringHom (g : GeometricMorphism J K)
    (A' : Sheaf K CommRingCat.{w}) {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    ∃ e : ((ringedDirectImage g).obj A').obj.obj (op V) →+* A'.obj.obj (op U),
      ∀ y, e y = evaluateDirectImageSection
        (F := (sheafCompose K (forget CommRingCat.{w})).obj A') g p y := by
  obtain ⟨e, he⟩ := cotangentPulledBackRingSections_exists g (A := (ringedDirectImage g).obj A')
    (((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _).symm (𝟙 _)) p
  refine ⟨e, fun y => (he y).trans ?_⟩
  rw [Equiv.apply_symm_apply]
  rfl

/-- A map into a ring detected by a jointly injective family of ring maps is a ring map when its
composites are. -/
private theorem exists_ringHom_of_jointly_injective {R S : Type*} [CommRing R] [CommRing S]
    {I : Type*} {T : I → Type*} [∀ i, CommRing (T i)] (e : ∀ i, S →+* T i)
    (he : ∀ y z, (∀ i, e i y = e i z) → y = z) (r : ∀ i, R →+* T i) (t : R → S)
    (ht : ∀ i x, e i (t x) = r i x) : ∃ f : R →+* S, ∀ x, f x = t x :=
  ⟨{ toFun := t
     map_one' := he _ _ fun i => by rw [ht, map_one, map_one]
     map_zero' := he _ _ fun i => by rw [ht, map_zero, map_zero]
     map_mul' := fun x y => he _ _ fun i => by rw [ht, map_mul, map_mul, ht, ht]
     map_add' := fun x y => he _ _ fun i => by rw [ht, map_add, map_add, ht, ht] }, fun _ => rfl⟩

/-- A ring map between bundled commutative rings comes from a morphism. -/
private theorem exists_commRingCat_hom (X Y : CommRingCat.{w}) (f : X →+* Y) :
    ∃ t : X ⟶ Y, t.hom = f :=
  ⟨CommRingCat.ofHom f, rfl⟩

/-- A family of values at all pulled back points, compatible with restriction, is the family of
values of a section of the direct image. -/
private theorem exists_section_of_values (g : GeometricMorphism J K) (F : Sheaf K (Type w)) {V : C}
    (r : ∀ U : D, (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U) →
      F.obj.obj (op U))
    (hU : ∀ (U U' : D) (f : U' ⟶ U)
      (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
      r U' ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p) =
        F.obj.map f.op (r U p)) :
    ∃ t : (g.R.obj F).obj.obj (op V),
      ∀ (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
        evaluateDirectImageSection g p t = r U p := by
  obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv g F V
  let m : g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) ⟶ F :=
    ⟨{ app := fun U => ↾(fun p => r U.unop p)
       naturality := fun U U' f => by
        ext p
        exact hU U.unop U'.unop f.unop p }⟩
  refine ⟨e.symm m, fun U p => ?_⟩
  rw [← he, Equiv.apply_symm_apply]
  rfl

/-- The ring map to sections of the direct image given by a compatible family of ring maps. -/
private theorem exists_directImage_ringHom_of_values (g : GeometricMorphism J K)
    (A' : Sheaf K CommRingCat.{w}) {V : C} (R : Type w) [CommRing R]
    (r : ∀ U : D, (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U) →
      (R →+* A'.obj.obj (op U)))
    (hU : ∀ (U U' : D) (f : U' ⟶ U)
      (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) (x : R),
      r U' ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p) x =
        A'.obj.map f.op (r U p x)) :
    ∃ f : R →+* ((ringedDirectImage g).obj A').obj.obj (op V),
      ∀ (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (x : R), evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj A') g p (f x) = r U p x := by
  have hsec : ∀ x : R, ∃ t : ((ringedDirectImage g).obj A').obj.obj (op V),
      ∀ (U : D) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
        evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj A') g p t = r U p x := fun x =>
    exists_section_of_values g ((sheafCompose K (forget CommRingCat.{w})).obj A')
      (fun U p => r U p x) (fun U U' f p => hU U U' f p x)
  choose t ht using hsec
  choose e he using fun i : (Σ U : D,
      (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) =>
    exists_evaluation_ringHom g A' i.2
  obtain ⟨f, hf⟩ := exists_ringHom_of_jointly_injective e
    (fun y z h => evaluateDirectImageSection_ext g
      (F := (sheafCompose K (forget CommRingCat.{w})).obj A') (V := V)
      (fun U p => (he ⟨U, p⟩ y).symm.trans ((h ⟨U, p⟩).trans (he ⟨U, p⟩ z))))
    (fun i => r i.1 i.2) t (fun i x => (he i (t x)).trans (ht x i.1 i.2))
  exact ⟨f, fun U p x => (congrArg _ (hf x)).trans (ht x U p)⟩

/-- A family of ring maps on pulled back sections, compatible with restriction in both variables,
comes from a map to the direct image of the sheaf of rings. -/
private theorem exists_hom_directImage_of_values (g : GeometricMorphism J K)
    {B : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (r : ∀ (V : C) (U : D),
      (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U) →
        (B.obj.obj (op V) →+* A'.obj.obj (op U)))
    (hU : ∀ (V : C) (U U' : D) (f : U' ⟶ U)
      (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : B.obj.obj (op V)),
      r V U' ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p) x =
        A'.obj.map f.op (r V U p x))
    (hV : ∀ (V V' : C) (v : V' ⟶ V) (U : D)
      (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U))
      (x : B.obj.obj (op V)),
      r V' U p (B.obj.map v.op x) =
        r V U ((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U) p) x) :
    ∃ T : B ⟶ (ringedDirectImage g).obj A', ∀ (V : C) (U : D)
        (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (x : B.obj.obj (op V)),
        evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj A') g p
          (T.hom.app (op V) x) = r V U p x := by
  have h : ∀ V : Cᵒᵖ, ∃ t : B.obj.obj V ⟶ ((ringedDirectImage g).obj A').obj.obj V,
      ∀ (U : D)
        (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V.unop))).obj.obj (op U))
        (x : B.obj.obj V), evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj A') g p (t.hom x) =
            r V.unop U p x := fun V => by
    obtain ⟨f, hf⟩ := exists_directImage_ringHom_of_values g A' (V := V.unop)
      (B.obj.obj V) (r V.unop) (hU V.unop)
    obtain ⟨t, ht⟩ := exists_commRingCat_hom (B.obj.obj V)
      (((ringedDirectImage g).obj A').obj.obj V) f
    exact ⟨t, fun U p x => (congrArg _ (RingHom.congr_fun ht x)).trans (hf U p x)⟩
  have h' : ∃ tr : ∀ V : Cᵒᵖ, B.obj.obj V ⟶ ((ringedDirectImage g).obj A').obj.obj V,
      ∀ (V : Cᵒᵖ) (U : D)
        (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V.unop))).obj.obj (op U))
        (x : B.obj.obj V), evaluateDirectImageSection
          (F := (sheafCompose K (forget CommRingCat.{w})).obj A') g p ((tr V).hom x) =
            r V.unop U p x :=
    ⟨fun V => (h V).choose, fun V => (h V).choose_spec⟩
  obtain ⟨tr, htr⟩ := h'
  have hnat : ∀ ⦃V V' : Cᵒᵖ⦄ (v : V ⟶ V'),
      B.obj.map v ≫ tr V' = tr V ≫ ((ringedDirectImage g).obj A').obj.map v := by
    intro V V' v
    ext x
    refine evaluateDirectImageSection_ext g
      (F := (sheafCompose K (forget CommRingCat.{w})).obj A') (V := V'.unop) (fun U p => ?_)
    refine (htr V' U p _).trans ((hV V.unop V'.unop v.unop U p x).trans ?_)
    exact ((evaluateDirectImageSection_section_map g
      ((sheafCompose K (forget CommRingCat.{w})).obj A') v.unop p ((tr V).hom x)).trans
      (htr V U _ x)).symm
  exact ⟨⟨{ app := tr, naturality := hnat }⟩, fun V U p x => htr (op V) U p x⟩

/-- A family of ring maps on pulled back sections, compatible with restriction in both variables,
comes from a map out of the inverse image of the sheaf of rings. -/
theorem exists_ringedInverseImage_hom_of_sections (g : GeometricMorphism J K)
    {B : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (r : ∀ (V : C) (U : D),
      (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U) →
        (B.obj.obj (op V) →+* A'.obj.obj (op U)))
    (hU : ∀ (V : C) (U U' : D) (f : U' ⟶ U)
      (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (x : B.obj.obj (op V)),
      r V U' ((g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map f.op p) x =
        A'.obj.map f.op (r V U p x))
    (hV : ∀ (V V' : C) (v : V' ⟶ V) (U : D)
      (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op U))
      (x : B.obj.obj (op V)),
      r V' U p (B.obj.map v.op x) =
        r V U ((g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op U) p) x) :
    ∃ s : (ringedInverseImage g).obj B ⟶ A',
      ∀ (V : C) (U : D)
        (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
        (x : B.obj.obj (op V)),
        cotangentPulledBackRingSections g s p x = r V U p x := by
  obtain ⟨T, hT⟩ := exists_hom_directImage_of_values g r hU hV
  refine ⟨((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _).symm T,
    fun V U p x => ?_⟩
  refine (evaluateDirectImageSection_ring g _ p x).symm.trans ?_
  rw [Equiv.apply_symm_apply]
  exact hT V U p x

end HodgeAtoms.Stack
