# Teorema #1631 de MILO — Ventana algebraica del régimen superior en c = 2 (h·N < 289 F² c³ y F²·N < 1156 c⁴)

**Autor / Author:** Guillermo Antonio Rojas Avilés (MILO, Honda, Tolima, Colombia — https://cuadradosmagicos3x3.com/)  
**Identificador formal / Formal identifier:** `MILO.Superior8178.ventana`  
**Fuente en MILO / MILO source:** `FORMAL_N3/Superior_8_178.lean` (Sección 8.178, L4–L22)  
**Verificación formal / Formal verification:** Lean 4.36.0 (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar o `0` axiomas) + Python/SymPy exacto.

---

## Resumen en Español

En el problema del cuadrado mágico $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, distintos y primitivos, con las ocho sumas mágicas iguales), los niveles $N_1$ ($\omega(E) = 1$) y $N_2$ ($\omega(E) = 2$) están cerrados en MILO. En el nivel $N_3$ ($\omega(E) = 3$, sector $c = 2$, Sección 8.178), el estudio del régimen superior e interiores con escala efectiva $E \le c h$ y cota cuadrática $(F^2 + 1)^2 \le 4 E$ depende de comprimir simultáneamente $h$, $F$ y $E$ en función de la razón $c$.

### Enunciado del Teorema #1631

Para todos $h, F, N, E, c \in \mathbb{N}$ tales que:
1. $E \le c h$,
2. $h^4 N < 289 F^2 E^3$,
3. $(F^2 + 1)^2 \le 4 E$,

se cumplen simultáneamente las dos cotas de ventana:
$$h N < 289 F^2 c^3 \qquad \text{y} \qquad F^2 N < 1156 c^4.$$

### Cuatro motores estructurales certificados

1. **Motor 1 (`motor1_puente_caja_universal_y_franja_1024_1631`):** acoplando el piso $297 \le N$ ($4\cdot 297 = 1\,188 > 1\,156$), demuestra la caja universal $F < 2 c^2$, $297 h < 289 F^2 c^3$, $h < 4 c^7$ y $E < (2 c^4)^2$, junto con su instanciación exacta en la franja $c = 1024$ ($F < 2\,097\,152$, $\sqrt{E} < 2\,199\,023\,255\,552$).
2. **Motor 2 (`motor2_forma_sin_c_y_corolario_interior_1631`):** demuestra la forma invariante sin parámetro $c$: $F^2 N h^4 < 1156 E^4$, y el corolario de concentración interior cuando $E = D G'$ y $D^2 \le 2 h$: $F^2 N D^4 < 18\,496 (G')^4$.
3. **Motor 3 (`motor3_positividad_forzada_y_escala_N0_1631`):** certifica que las hipótesis de `ventana` fuerzan automáticamente $0 < F, E, c, h$, y generaliza las cotas a cualquier piso $N_0 \le N$.
4. **Motor 4 (`motor4_necesidad_hipotesis_y_testigos_optimos_1631`):** prueba la optimalidad del umbral $297$ ($4\cdot 288 < 1156 = 4\cdot 289 < 4\cdot 297$), un testigo explícito de satisfacibilidad $(1, 1, 1, 1, 1)$, y contraejemplos que prueban la necesidad estricta de $E \le c h$ y $(F^2 + 1)^2 \le 4 E$.

### Delimitación honesta del alcance

El Teorema #1631 y sus motores certifican incondicionalmente la reducción de ventana, la caja universal bajo $N \ge 297$ y el corolario interior $18\,496 (G')^4 > F^2 N D^4$ en el sector $c = 2$. No cierran por sí solos el régimen $E > 1024 h$, los interiores sin este enlace, el cierre global de $N_3$ ni el problema general $9/9$ con $\omega(E) \ge 4$.

---

## English Summary

In the strictly positive $3\times 3$ magic square of squares problem ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, nine distinct primitive squares with all eight magic sums equal), levels $N_1$ ($\omega(E) = 1$) and $N_2$ ($\omega(E) = 2$) are closed in MILO. At level $N_3$ ($\omega(E) = 3$, sector $c = 2$, Section 8.178), **Theorem #1631** (`ventana`) proves in pure Lean 4 (no Mathlib dependency) that for all natural numbers $h, F, N, E, c$ satisfying $E \le c h$, $h^4 N < 289 F^2 E^3$ and $(F^2 + 1)^2 \le 4 E$, both window bounds hold simultaneously: $h N < 289 F^2 c^3$ and $F^2 N < 1156 c^4$.

The verified package certifies four structural engines: the universal box under $N \ge 297$ ($F < 2c^2$, $h < 4c^7$, $E < (2c^4)^2$) with its exact $c = 1024$ instantiation; the $c$-free invariant $F^2 N h^4 < 1156 E^4$ and the interior concentration corollary $F^2 N D^4 < 18\,496 (G')^4$; automatic strict positivity $0 < F, E, c, h$; and sharp optimality/necessity witnesses.

---

## Contenido del paquete (12 archivos canónicos)

| Archivo | Descripción |
|---|---|
| `Articulo_Cientifico_Teorema_1631.pdf` / `.tex` | Artículo científico autocontenido (A4, márgenes 2.5 cm, `ALL_OK=True`). |
| `Demostracion_Completa_Teorema_1631.pdf` / `.tex` | Demostración completa paso a paso (A4, márgenes 2.5 cm, `ALL_OK=True`). |
| `Teorema1631Ventana.lean` | Extracto puro del Teorema #1631 (`0 sorry`, Lean 4 núcleo). |
| `Teorema1631VentanaVerificado.lean` | Módulo Lake con los 4 motores estructurales y Teorema Maestro. |
| `VERIFICACION_FINAL_LEAN.txt` | Resumen de certificación formal Lean 4 + Python/SymPy + MiKTeX. |
| `verificacion_lean_registro.txt` | Registro íntegro de compilación serial en Lean 4.36.0. |
| `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` | Configuración reproducible de Lake para Lean 4.36.0. |
| `README.md` | Documentación científica bilingüe (Español / English). |
